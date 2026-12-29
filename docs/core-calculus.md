# A core calculus for sandbox policy compilation

This is the publication-sized distillation of `docs/formal-semantics.md` (source language, POSIX interface, P1–P3,
L1–L3, T1) and `docs/backend-semantics.md` (backend operational semantics, T2, §7 hardening soundness). Every symbol,
rule and theorem label is the one those documents use, and §4 crosswalks to their full proofs, the implementation and
the regression suites. Nothing here asserts kernel behaviour: each behavioural clause carries a model-assumption tag
$\mathbf{(A\text{-}\cdot)}$ and the oracle status recorded in `docs/audit-catalog.md` §3.

## 1. One unified operational semantics

### 1.1 The declarative policy language $\mathcal L_P$

Fix an alphabet $\Gamma$ of name characters excluding slash and NUL, and let $N=\Gamma^+\setminus\{\mathtt{.},
\mathtt{..}\}$ be the names. An absolute path is a word in $X=N^*$; $\varepsilon$ is the root, $p\preceq q$ component
prefix, $|p|$ the component count. Excluding `.` and `..` is checked, not assumed: `_check_name` raises on both, and on
slashes, NUL and surrogates (`completeness/residuals.py:39`).

```text
selector ::= Literal(path) | Subpath(path) | Glob(pattern)
pattern  ::= "/" | "/" segment ("/" segment)*         segment ::= "**" | piece+
piece    ::= quoted-character | ordinary-character | "?" | "*" | "{" branch ("," branch)+ "}"
rule     ::= ReadAllow(selector) | ReadDeny(selector) | WriteAllow(selector) | WriteDeny(selector)
```

A recursive segment is admitted only as a whole component. $L(\mathrm{Literal}(p))=\{p\}$, $L(\mathrm{Subpath}(p))=
\{pq\mid q\in X\}$, and a glob's language is the component-wise product of its segment languages with `**` denoting
$N^*$. A literal field and a syntactically identical glob denote different sets, a distinction a compiler must preserve.

A policy is $P=(W,W_w,T,B_R,A_R,D_R,A_W,D_W,G,H,\Phi)$: workspace roots $W$ with writable subset $W_w$; auxiliary
writable roots $T$ (membership in $T$ alone confers no workspace status); baseline read region $B_R$; the four rule
families; protected selectors $G$; host-observed locations $H$; and a finite family $\Phi$ of total Boolean predicates
on a request context $c$, which can constrain but never grant. The derived regions are $R_P=(L(B_R)\setminus L(D_R))
\cup L(A_R)$, $U_P={\downarrow}(W_w\cup T)\cup L(A_W)$, $W_P=U_P\setminus(L(D_W)\cup L(G))$, $D^r_P=L(D_R)\setminus
L(A_R)$, $D^w_P=L(D_W)\cup L(G)$, $H_P=L(H)\cap{\downarrow}W$. A successful observation is $e=(c,R_e,W_e)$ — context
plus finite canonical read and write locations, creation counting as writing — with $\mathrm{Permit}_P(e)\iff
R_e\subseteq R_P\wedge W_e\subseteq W_P\wedge\bigwedge_{\phi\in\Phi}\phi(c)$. No assumption requires $H_P\subseteq
L(G)$, so P3's obligation is not a consequence of P1's.

`PolicySpec` (`ir/policy.py:246`) is the implementation surface: its fields `workspace_root`, `extra_writable_roots`,
`read_baseline`, `read_allow`, `read_deny`, `write_allow`, `write_deny`, `protected_canonical_paths` and
`nonexistent_targets` instantiate $W,T,B_R,A_R,D_R,A_W,D_W,H$ and the $\mathrm{Slot}$-resolving targets of §1.2.
Descriptor control is a declared command set $S^\star\subseteq_{\rm fin}\mathrm{Cmd}$ (Def. 3.16), carried as
`HardeningConfig.block_fcntl_commands = (80, 110)` (`harden/diagnostics.py:46`); $\mathrm{Cmd}$ is deliberately given
**no** interpretation, so the obligation is coverage of $S^\star$, never a claim about a numeral's meaning.

### 1.2 Mutable POSIX state and a six-rule transition system

A snapshot is $F=(I,r,K,E,V,B,S,M,J)$: object identities $I$ with directory root $r$; kinds $K:I\to\{\mathrm{dir},
\mathrm{reg},\mathrm{sym}\}$; the finite **partial** map $E:I_{\rm dir}\times N\rightharpoonup I$ holding each directory
entry under its on-disk spelling; volume identities $V$; contents and host-visible metadata $B$; link texts $S$; the
mount table $M$ of namespace views with their roots and attachment locations; and the object-indexed Landlock rights map
$J$. An absent slot is an *undefined pair* in $E$, never an identity — giving it one would equate the absence of a name
with the existence of an object.

The platform parameter unfolds as $\theta=((\approx_d)_{d\in I_{\rm dir}},L_{\max},\mu,\mathrm{tbl}_\theta)$: a
per-directory name equivalence with **at most one stored spelling per class**, a per-request link budget ($L_{\max}=40$
in the reference instantiation), a namespace view and a versioned command table. Resolution $\mathrm{resolve}_\theta
(F,p,f)\in\{\mathrm{Found}(i,q,m),\mathrm{Slot}(d,n,q,m),\mathrm{Error}(\epsilon)\}$ is the deterministic, terminating
closure of nine small-step rules over configurations $\langle d,\ell,q,m,c\rangle$ (backend §2.2). Its load-bearing
clause is $\mathbf{(A\text{-}canon)}$: \textsc{R-Dir}, \textsc{R-Leaf} and \textsc{R-NoFollow} append the **stored**
spelling $\hat n$, while \textsc{R-Slot} appends the **requested** $n$. Case variants of an *existing* path therefore
yield the identical canonical path $q$ (Prop. 2.6), so no predicate of the form $x\preceq q$, $q=x$ or "$\rho$ matches
$q$" is evadable by varying requested case; two *creation* requests at case-variant vacant names are nonetheless
classified differently (Prop. 2.7). Kernel probing on APFS put the assumption in the model in this direction; the model
takes no position on volumes it has not probed, each of which retains `NEEDS-MACOS-ORACLE`.

Every request factors through $(\mathrm{resolve}_\theta,\ \mathrm{dec}_b,\ \mathrm{update})$. With \textsc{Auth}
abbreviating $\forall\alpha\in\mathrm{Req}(s,a).\,\mathrm{dec}_b(Q_b,\alpha)=\mathsf{allow}$, one \textsc{Deny} rule
covers every request and the nine operations group into six families:

| # | Family | Resolution | Required atoms $\mathrm{Req}$ | Effect on $F$ | $e$ on success |
| ---: | --- | --- | --- | --- | --- |
| 1 | `OPEN_READ` \textsc{(ORd)} | $\mathrm{Found}$, $f=\mathrm{true}$ | $\textsf{rd-meta}@q$, $\textsf{rd-data}@q$ | none | $R_e=\{q\}$ |
| 2 | `OPEN_WRITE` \textsc{(OWr)}, `CREATE_FILE` \textsc{(Cr)}, `MKDIR` \textsc{(Mk)} | $\mathrm{Found}$ / $\mathrm{Slot}$ | $\textsf{wr-data}@q$ / $\textsf{wr-create}@q$ at kind $\mathrm{reg}$, $\mathrm{dir}$ | $B(i)$ updated / fresh $i$, $E(d,n){:}=i$ | $W_e=\{q\}$ |
| 3 | `UNLINK` \textsc{(Un)} | $\mathrm{Found}$, $f=\mathrm{false}$ | $\textsf{wr-unlink}@q$ at kind $K(i)$ | $E(d,n)$ undefined | $W_e=\{q\}$ |
| 4 | `RENAME` \textsc{(Rn)} | $\mathrm{Found}$ source; $\mathrm{Slot}$ or $\mathrm{Found}$ target | $\textsf{wr-unlink}@q_1$, $\textsf{wr-create}@q_2$, and $\textsf{wr-unlink}@q_2$ if occupied | entry moved | $W_e=\{q_1,q_2\}$ |
| 5 | `SYMLINK` \textsc{(Sy)}, `LINK` \textsc{(Ln)} | $\mathrm{Slot}$ (\textsc{Ln}: plus $\mathrm{Found}$ source) | $\textsf{wr-create}@q$ at kind $\mathrm{sym}$ / $\textsf{rd-meta}@q_1,\textsf{wr-create}@q_2$ | fresh $i$, $S(i){:}=t$ / $E(d_2,n_2){:}=i_1$ | $W_e=\{q\}$ / $R_e=\{q_1\},W_e=\{q_2\}$ |
| 6 | `FCNTL_OP` \textsc{(Fc)} | $\mathrm{ht}(\mathit{fd})=(i,q,m)$ | $\textsf{fcntl}@q$ carrying $\mathit{cmd}$ | none | $R_e=W_e=\varnothing$; $c$ carries $\mathit{cmd}$ |

$\mathbf{(A\text{-}atomic)}$ A denied or failed atomic request has no persistent filesystem effect. Family 4 carries the
weight of §§2–3 and is gated by four side conditions — $\textsc{SameVol}$: $V(d_1)=V(d_2)$; $\textsc{SameMount}$:
$m_1=m_2\wedge\mathrm{mount\_of}(M,q_1)=\mathrm{mount\_of}(M,q_2)$; $\textsc{NoCycle}$: $K(i_1)=\mathrm{dir}\Rightarrow
q_1\not\preceq q_2$; $\textsc{KindFit}$: an occupied target has the same kind and, if a directory, is empty — plus, for
a cross-directory move at Landlock ABI $\ge2$, the premise $\mathrm{refer\_ok}$ of §1.3. Neither $\textsc{SameVol}
\Rightarrow\textsc{SameMount}$ nor its converse holds, so the conjunction is not redundant (Prop. 4.10): a cross-device
failure, a namespace-induced one and a policy denial are three distinct outcomes. \textsc{Rn} is the **unique** modelled
operation that changes an object's ancestor chain without destroying the object, which is why denying
$\textsf{wr-unlink}$ at every member of the relocation frontier $\mathrm{Front}(F,o)=\{q:q\preceq o,\,q\neq
\varepsilon\}$ pins $o$'s canonical path (Thm. 3.14) — and why, the frontier being a $\preceq$-chain, one relocation of
its least unguarded member clears the whole chain at once (Cor. 3.15). \textsc{Ln} is restricted to regular files, so it
aliases data but cannot relocate a guarded ancestor. The observation map is **adequate** (Prop. 2.10): every component
of $F$ a successful rule changes lies at a canonical path that rule records — without which an empty effect map would
make every authorization proof vacuous.

### 1.3 Three backend decision predicates

Atoms are $\alpha=(\mathrm{op},\mathrm{ctx})$ with $\mathrm{Op}_{\rm atom}=\{\textsf{rd-data},\textsf{rd-meta},
\textsf{wr-data},\textsf{wr-create},\textsf{wr-unlink},\textsf{wr-mode},\textsf{fcntl}\}$ and $\mathrm{ctx}=\langle
q,m,i,\kappa,\mathit{cmd}\rangle$. Each backend supplies one $\mathrm{dec}_b:Q_b\times\mathrm{Op}_{\rm atom}\to
\{\mathsf{allow},\mathsf{deny}\}$.

| | $\mathrm{Perm}_{\rm SBPL}$ | $\mathrm{Perm}_{\rm bwrap}$ | $\mathrm{Perm}_{\rm LL}$ |
| --- | --- | --- | --- |
| Prepared program | $(\mathrm{ver},\mathrm{Imp},\delta_0,\pi,\langle r_1..r_n\rangle)$ | $([m_1..m_n],\Pi,\mathrm{Syn})\Rightarrow M$ | $(\alpha,\mathcal H,J,\mathrm{comp},\mathrm{Skip})$ |
| Decision | $\mathrm{act}(r_{\max\mathrm{Match}(Q,\alpha)})$, else $\delta_0$: **last match wins over covering tokens**, $\mathrm{Match}=\{j:\exists t\in\mathrm{ops}(r_j).\,\mathrm{tok}(\alpha)\le t\wedge\mathrm{Sat}_\pi(\varphi_j,\alpha)\}$ | $\mathsf{deny}$ iff $\neg\mathrm{vis}(M,q)$, or $\alpha$ is a write atom and $\mathrm{rw}(M,q)=\mathsf{ro}$ | $\mathsf{allow}$ iff $\mathrm{need}(\alpha)\cap\mathcal H\subseteq\mathrm{granted}(F,J,i_\alpha)=\bigcup_{a\in\mathrm{Anc}(F,i_\alpha)}J(a)$ |
| Keyed to | the **canonical** path $q$ and the vnode kind; $\mathrm{Regex}$ on the string rendering $\mathrm{str}(q)$; $\mathrm{FcntlCommand}(S)$ on $\mathit{cmd}$ | $\mathrm{mount\_of}(M,p)=\max_{(\lvert\mathrm{dst}(\mu)\rvert,\mathrm{idx}(\mu))}\{\mu\in\mathrm{live}(M):\mathrm{dst}(\mu)\preceq p\}$ — longest surviving prefix, latest stacked record as tie-break | setup inodes: $\mathrm{dom}(J)\subseteq I_{F_0}$; creation and removal evaluated at the **parent** |
| Mutability | $Q$ immutable; Prop. 3.9: deny-last stratification makes the conclusion independent of the evaluation convention | $M$ written only by $\mathrm{eval\_setup}$; a bind pins a host *object*, not a path (Lemma 4.4) | $J$ immutable (Lemma 5.9) but $\mathrm{granted}$ is **not** (Lemma 5.10) |
| Structural limit | exact single-name scope expressible | placeholder occupies exactly the protected name | exact single-name creation scope **inexpressible** (Cor. 5.17) |

$\mathbf{(A\text{-}occlude)}$ A record at $x$ with stacking index $s$ occludes every record at $y\succeq x$ with smaller
index, so a depth-sorted plan is occlusion-free (Prop. 4.7). $\mathbf{(A\text{-}inherit)}$ Rights accumulate downward
along the *current* hierarchy, so relocation shrinks a grant when the sink is unprivileged (Cor. 5.11) and grows one
when it is privileged (Cor. 5.12). ABI v2's `REFER` forecloses the second: for a cross-directory move of $i_1$ from
$d_1$ to $d_2$, $\mathrm{refer\_ok}$ requires $\texttt{REFER}\in\mathrm{granted}(F,J,d_1)$, $\texttt{REFER}\in
\mathrm{granted}(F,J,d_2)$ and the **non-widening** conjunct $\mathrm{granted}(F,J,d_2)\cap\mathcal H\subseteq
\mathrm{granted}(F,J,d_1)\cap\mathcal H$, yielding grant monotonicity along every run (Thm. 5.15).
$\mathbf{(A\text{-}refer)}$ fixes the complementary case: at $\alpha\ge2$ with $\texttt{REFER}\notin\mathcal H$ every
cross-directory \textsc{Rn} and \textsc{Ln} yields $\mathrm{error}(\textsc{exdev})$ — refusal, not licence. Finally a
`PATH_BENEATH` rule is built from an *opened descriptor*, so a path resolving to $\mathrm{Slot}$ or $\mathrm{Error}$
contributes no entry to $J$ and is recorded in $\mathrm{Skip}$ (Lemma 5.16): **the existing-inode precondition**.
Descriptor commands lie outside both Linux backends' vocabularies ($\mathrm{need}(\textsf{fcntl})=\varnothing$;
$\mathrm{dec}_{\rm bwrap}$ ignores $\textsf{fcntl}$), so N7 is a mandatory *separate-layer* obligation there, not a rule
(Prop. 7.26).

### 1.4 The three verification obligations

Write $\mathrm{Runs}^{\le k}_b$ for runs of at most $k$ request transitions from the prepared initial state, counting
failed requests, and $\mathrm{Eff}_b(\rho)$ for the projected successful observations.

* **P1 · compilation soundness.** $\forall\rho\in\mathrm{Runs}^{\le k}_b\ \forall e\in\mathrm{Eff}_b(\rho).\ R_e\cap
  D^r_P=\varnothing\wedge W_e\cap D^w_P=\varnothing$. Full refinement strengthens the conclusion to
  $\mathrm{Permit}_P(e)$ and strictly implies this form.
* **P2 · cross-backend reachable-judgment equivalence.** With $O_b(s)$ the common judgments true at $s$ under a fixed
  workspace alphabet and projection, $\mathrm{Reach}_b(k)=\bigcup_{\rho\in\mathrm{Runs}^{\le k}_b}O_b(\mathrm{last}
  (\rho))$ and $\mathrm{P2}(k)\iff\mathrm{Reach}_{b_1}(k)=\mathrm{Reach}_{b_2}(k)$. Equality of reachable judgments
  does **not** imply equality of trace languages.
* **P3 · persistent configuration integrity.** For $F_\rho=\mathrm{finish}_b(\mathrm{last}(\rho))$, $\forall\rho$
  normally terminating $\forall h\in H_P.\ v(F_\rho,h)\neq\bot\Rightarrow v(F_\rho,h)=v(F_0,h)$. The comparison always
  uses the original locations, a final-state equality test is insensitive to transient changes, and an error is never
  identified with absence.

## 2. Theorem 1 — residual-quotient conditional small-scope completeness

### 2.1 The negative result: no universal cutoff at fixed $F_0$

**Lemma (fixed-$F_0$ impossibility; `docs/formal-semantics.md` §5.1).** Let $m(P)$ be the largest component count of a
written selector. Hold $\mathrm{Glob}(/**/\texttt{leaf})$ fixed and, for each $n$, take a rooted chain of $n$
directories followed by its sole file `leaf`. The only match sits at depth $n+1$ while the syntax has depth two, so the
depth of a *shortest existing match* is not bounded by $m(P)$; the elementary tree-construction argument gives a
matching lower bound of $n$ steps, since one request raises the height by at most one. Hence **neither three nor four
follows as a universal cutoff** from finite syntax, finite snapshots or a bounded link budget. Logically this refutes
$\exists k^\star\forall F_0\forall j.[\,j\text{ reachable}\Rightarrow\exists\rho\in\mathrm{Runs}^{\le k^\star}_b.\ j\in
O_b(\mathrm{last}(\rho))\,]$; Theorem 1 proves the logically independent statement in which $F_0$ is quantified
**existentially alongside** the trace.

### 2.2 The residual automaton, witness contraction (Algorithm 1), and syntactic synthesis (Algorithm 2)

For the selector languages $L_1,\dots,L_t$ of $P$ — those of $B_R,A_R,D_R,A_W,D_W,G,H$ together with $W,W_w,T$ read as
$\mathrm{Subpath}$ selectors — the right congruence is $u\equiv_P u'\iff\mathcal R(u)=\mathcal R(u')$, where
$\mathcal R(u)=(\{z:uz\in L_i\})_{i=1}^t$. L3 gives: $\mathcal R(u)=\mathcal R(uv)$ licenses replacing $uvz$ by $uz$ in
every $L_i$; the reachable class set $Q_P$ is finite, because a finite tuple of segment positions determines all
residuals; and $D_{\rm sel}(P)=\max_{R\in\mathrm{im}(\mathcal R)}\min_{\mathcal R(u)=R}\lvert u\rvert$ bounds the
shortest representatives. $Q_P$ is realized as a minimal Moore machine whose output is the *whole* membership vector —
`ResidualAutomaton` with `d_sel`, `state_count`, `representatives` (a BFS, hence shortest, representative per class) and
`contract_path` (`completeness/residuals.py:274`).

We keep the **proof-side witness contraction** and the **tool-side $\tau$-free world synthesizer** explicitly distinct:

**Algorithm 1 · $\mathtt{contract\_witness}(P, F_0, \tau, o^\star)$ (proof side, Lemma E1)** — given a concrete
counterexample $(F_0,\tau)$, prunes unreferenced paths and contracts retained paths via `ResidualAutomaton` into a
bounded witnessing snapshot $F_0^\ast$ of depth $\le D_{\rm sel}(P)+2$:

```text
contract_witness(P, F0, tau, o*):
 1  A   := ResidualAutomaton(selectors(P))              # Q_P, D_sel(P), shortest reps
 2  Ret := Front(o*) ∪ ⋃_{a∈tau} ⋃_{p∈operands(a)} Front(p) ∪ { dst(μ) : μ ∈ M_Q }
 3  Ret := prefix_closure({ A.contract_path(u) : u ∈ Ret })      # one rep per class (L3)
 4  F0* := { NodeSpec(u, DIR if u is a proper prefix else kind(u)) : u ∈ Ret }
 5  F0* += absent_paths(P.nonexistent_targets)          # Slot-resolving targets stay vacant
 6  F0* += staging_slots(free_dir=1, sym=1, free_file=1) + volumes(...)  # groups (b)-(d)
 7  return WorldSpec(F0*)
```

Lines 1–3 are L2 pruning then L3 contraction; line 6 supplies groups (b)–(d) of Lemma E1's depth table (relocation sink
and symlink decoy at depth $\le D_{\rm sel}+1$; free file slot at depth $\le D_{\rm sel}+2$), which is why the bound is
$D_{\rm sel}(P)+2$ and not $D_{\rm sel}(P)$.

**Algorithm 2 · $\mathtt{synthesize\_initial\_world}(P)$ (tool side, $\tau$-free)** — implemented at
`auto_loop.py:452`, computes a finite `WorldSpec` from $P$'s syntax *alone* without knowing $\tau$ in advance: it builds
the same `ResidualAutomaton` (`completeness/residuals.py:274`), retains every shortest class representative nonzero on a
discriminating selector coordinate within depth $\le D_{\rm sel}(P)+2$, prefix-closes them, adds declared
`absent_paths`, staging slots (`free_file_slots=1`, `free_dir_slots=0` by default unless configured, `symlink_slots`),
`volumes`, and `aliases`, and validates the world (`verifier/filesystem.py:78,95`; IR-side counterpart `derive_world` at
`verifier/properties.py:55`). Algorithm 2 serves as a syntactic over-approximation of Algorithm 1's retained set for
traces whose operands lie in discriminating residual classes within the depth budget; **tool completeness over a
particular synthesized world is conditional on that syntactic containment `(A-cover-syn)`**, so implementation UNSAT
is scoped to the generated world and bound unless `(A-cover-syn)` is discharged separately. That one $\tau$-free
synthesizer drives the whole automatic loop with **no per-case hand-written fixture or trace**: `verify_lowered` (`:931`)
lowers once through `lower_unified_validated` and model-checks, degrading to `status="unknown"` rather than `unsat` on
any surviving unsupported construct; `witness_to_oracle_case` (`:1065`) translates a solver witness step-for-step into a
replayable `OracleCase` over the *same* $F_0$, so the solver's world and the POSIX fixture cannot drift; and
`run_auto_loop` (`:1310`) with `run_differential_auto_loop` (`:1462`) drive synthesis, compilation, verification,
hardening and re-verification end to end.

### 2.3 Theorem 1

**Theorem 1 (residual-quotient conditional small-scope completeness; `docs/formal-semantics.md` §5.3 T1,
`docs/backend-semantics.md` §6.6 T2, Cor. 6.8).** Assume the model assumptions $\mathbf{(A\text{-}canon)}$,
$\mathbf{(A\text{-}atomic)}$, $\mathbf{(A\text{-}order)}$, $\mathbf{(A\text{-}occlude)}$, $\mathbf{(A\text{-}inherit)}$,
$\mathbf{(A\text{-}refer)}$ and the closure hypotheses on the admissible set $\mathrm{Adm}$: $\mathbf{(H1)}$
reachability, $\mathbf{(H2)}$ quotient, $\mathbf{(H3)}$ contraction, $\mathbf{(H4)}$ plan locality, $\mathbf{(H5)}$
depth-form budgets. Let $P$ be a policy, $b\in\{\mathrm{SBPL},\mathrm{bwrap},\mathrm{Landlock}\}$, $\Pi\in
\{\mathrm{P1},\mathrm{P2},\mathrm{P3}\}$ and $o^\star$ a single target. Then $\mathrm{ECVP}(P,b,\Pi,o^\star,\infty)\iff
\mathrm{ECVP}(P,b,\Pi,o^\star,4)$, and the witness may be taken over the snapshot of Algorithm 1, with
$\operatorname{depth}(F_0^\ast)\le D_{\rm sel}(P)+2$ and $\lvert I^\ast\rvert\le 2D_{\rm sel}(P)+5+\lvert M_Q\rvert$.
The constant $k^\star=4$ is **attained across witness classes**: each of $k\in\{0,1,2,3,4\}$ is realized by a nonempty
class of Table 6.A (K0; K1a–K1f; K2; K3a–K3b; K4a–K4b), where necessity of $k$ roles is established from each class's
fixed canonical snapshot $F_0^\ast$ (with target slot occupied or damage parent absent; `docs/backend-semantics.md`
§6.6). Under unconstrained existential $F_0$, a different admissible snapshot can realize the same violation class in
fewer steps unless the policy or compiler forces those initial shape conditions; likewise, in the `bwrap` $k=4$ ablation
under `H-BWRAP-1..5`, step 0 `UNLINK` vacates an occupied slot in Algorithm 2's synthesized world (`free_file_slots=1`,
`free_dir_slots=0`). Theorem 1 is therefore stated as a **conditional four-step small-scope upper bound** rather than an
unconditional existential lower bound.

*Proof sketch.* Lemma E1 prunes, then contracts: $q_{\rm ret}$ forgets every object all of whose canonical paths lie
outside $\mathrm{Ret}$, discharging L2's two conditions via Lemma 2.4 (path locality), Prop. 2.10 (adequacy) and
$\mathbf{(H4)}$–$\mathbf{(H5)}$ (plan transport); L3 then replaces each retained path by a shortest representative of
its residual class, admissible by $\mathbf{(H3)}$. Lemma E2 compresses the trace under four moves — (C-del) deletion,
(C-fold) folding a preparatory step outside $\mathrm{Ret}$ into $F_0^\ast$, (C-abs) absorption of two de-guard renames
into one by Cor. 3.15, (C-idem) idempotence of two restorations — and accounts $\lvert\tau^\ast\rvert=d_\varsigma+1+
[\,\Pi=\mathrm{P3}$ and the location bit must be restored$\,]$ over the finite single-target abstraction $\varsigma$
(shape, guard vector, location bit, value bit). The de-guard role costs exactly one step because every guard relevant to
$o^\star$ is keyed to a member of the $\preceq$-chain $\mathrm{Front}(F,o^\star)$; the shape role costs exactly one
because "vacate" needs $\mathrm{shape}=\mathrm{Fnd}_\ast$ while "make-parent" needs $\mathrm{shape}\in\{\mathrm{Slot},
\mathrm{Err}(\textsc{enoent})\}$ — distinct values of one deterministic function, so **at most one of the two is ever
required**, which is the exact reason the bound is four and not five. Cor. 6.8 instantiates T1's quotient with
$N_{\mathrm q}\le5$, reproducing $k^\star=4$: T2 discharges T1's hypotheses for this fragment rather than replacing it.
Full proofs: `docs/formal-semantics.md` §§5.2–5.3 and `docs/backend-semantics.md` §§6.4–6.7. $\square$

**Scope and measurement.** $\mathbf{(H1)}$ is load-bearing: with $\mathrm{Adm}$ a pristine fixture it fails and §2.1's
chain family reapplies verbatim (Remark 6.3), so Theorem 1 is about verification harnesses that *materialize their own
fixtures* and says nothing about a deployment whose filesystem is given. The hypotheses are **measured, not
discharged**: `classify_small_scope_eligibility` turns $\mathbf{(H1)}$–$\mathbf{(H5)}$ into one typed `HypothesisCheck`
each and emits the witnessing depth bound $D_{\rm sel}+2$ only when all five pass (`completeness/eligibility.py:80`). On
a 200-workspace synthetic corpus **185/200 = 92.50%** of policies satisfy them under the declared existential,
depth-budgeted harness — per hypothesis **96.00 / 100.00 / 100.00 / 100.00 / 96.50** — the 15 exceptions decomposing
exactly into 8 $\mathbf{(H1)}$ and 7 $\mathbf{(H5)}$ failures with no policy failing two, those 8 $\mathbf{(H1)}$ rows
being Remark 6.3 itself. The same checker run over **30 real open-source repositories** (27,912 real regular files;
`runs/stage3-oss-corpus/oss-eval-report.json`) puts **30/30 = 100.0%** inside the existential O-2 contract, every
hypothesis at 30/30, with $D_{\rm sel}\in[6,11]$ and 76–157 residual states — while a depth-3 baseline scan misses
**16 of 29** real `.env*` files across 4 of those repositories, which is the budget biting in the other direction. The
checker's own contract is that closure, locality and budget conditions are declarations about the harness and compiler,
which a policy alone cannot establish, and no solver verdict is implied: Theorem 1 stays conditional.

## 3. Theorem 2 — monotone hardening soundness and the Landlock collateral bound

### 3.1 The fifteen monotone transformations

$\mathcal T_b$ maps a prepared program and a protected selector family $\mathcal S$ either to a hardened program with a
diagnostic record, or to a **rejection** carrying an `error`-severity diagnostic, which the installation contract
forbids installing. Every claim below is conditioned on acceptance: a rejected plan asserts nothing and protects
nothing. Entry points are `harden_sbpl`, `harden_bwrap`, `harden_landlock`; flags are fields of `HardeningConfig`.

| Backend | Transform | Compiler invariant restored | Fail-closed? | 1-pass idempotence |
| --- | --- | --- | :-: | --- |
| SBPL | H-SBPL-1 canonical deny-last stratification | N5 — (S1) and (S2) of Def. 3.8, hence Prop. 3.9 | — | asserted by H-SBPL-5 |
| SBPL | H-SBPL-2 brace-expanded, wildcard-intermediate ancestor unlink pinning | N2 — ancestor-completeness (Def. 3.13), hence Thm. 3.14 | — | duplicate-filtered |
| SBPL | H-SBPL-3 missing-target creation guards and declared read denials | N4 — all three write tokens plus `file-read*` denied at the target at **every** kind, $\mathrm{Slot}$ included | — | duplicate-filtered |
| SBPL | H-SBPL-4 `fcntl` command guards | N7 — command coverage (Def. 3.16) via Lemma 3.17 | — | set-valued |
| SBPL | H-SBPL-5 normalization certificate | N1 — round trip, grant preservation, fallback preservation, fixed point | **yes** | the assertion itself |
| SBPL | H-SBPL-6 additive repair of double-escaped raw-regex deny literals | N1 — the emitted surface denotes what it says; `require-not` nodes and all allow clauses copied verbatim | **yes** | one pass even on quadruple escaping; a failed fixed point **returns** an inspectable rejection |
| bwrap | H-BWRAP-1 stratified read-only mount overlays | N5 — Prop. 4.7's sort hypothesis; no writable record revived under a read-only parent | — | permutation |
| bwrap | H-BWRAP-2 read-only restriction of covering mounts | N6 — $\mathrm{rw}(M,q)=\mathsf{ro}$ at and below every protected target, hence Lemma 4.8 | — | $\mathsf{ro}$ is a fixed point |
| bwrap | H-BWRAP-3 refusal of missing-allow parent widening | N4 — boundary (B3); Lemma 4.12's widened plan is rejected, never emitted | **yes** | refusal |
| bwrap | H-BWRAP-4 depth-complete, empty-directory-inclusive coverage | N3, N6 — boundaries (B1), (B2) | **yes** | coverage test |
| bwrap | H-BWRAP-5 plan certificate | N6 — argv round trip, no writable mount introduced, fixed point | **yes** | the assertion itself |
| bwrap | H-BWRAP-6 identity ancestor mountpoint pinning (`--bind anc anc`) | N6 / Remark 7.20 `(M3)` — pins proper ancestors strictly between surviving writable roots and protected read-only overlays, blocking parent-directory swap | — | duplicate-filtered |
| Landlock | H-LL-1 ABI-monotone `handled_access_fs` with forced `REFER` | N8 — $\mathcal H\subseteq\mathcal A_\alpha$, every grant $\subseteq\mathcal H$, $\texttt{REFER}\in\mathcal H$ at $\alpha\ge2$ | **yes** | mask union |
| Landlock | H-LL-2 missing-target ancestor tightening | N4 — $\mathcal C_{\rm mk}$ removed from every covering directory grant, $\mathcal W_\alpha$ from every grant covering or covered by a protected path | — | set difference |
| Landlock | H-LL-3 unsafe-symlink rejection | N4 — $\mathrm{dom}(J)$ restricted to objects whose resolution path the workload cannot alter | **yes** | refusal |

H-SBPL-6's residue deserves one word of care: a doubly escaped deny does not *mis-order*, it fails to match at all. By
§3.3 the surfaces `#"\\."` and `#"\."` denote **disjoint** languages, so the repair moves between incomparable
languages; substitution would not be a restriction and addition is, which is why the pass retains the original clause
and emits the repaired one beside it.

### 3.2 Theorem 2

**Theorem 2 (unbounded hardening soundness and collateral lower bound).** Let $\mathcal T_b$ accept with $\mathcal S$
satisfying $\mathbf{(C\text{-}cover)}$ $D^w_P\cup H_P\subseteq L(\mathrm{br}(\mathcal S))$, under the Table 8.C side
conditions — $\mathbf{(C\text{-}read)},\mathbf{(S0)}$ for SBPL; $\mathbf{(M1)}$–$\mathbf{(M4)}$ and
$\mathbf{(C\text{-}disj)}$ for bwrap; $\mathbf{(C\text{-}LL)}$ and $\alpha\ge2$ for Landlock — together with
$\mathbf{(C0)}$ and, for the context-predicate conjunct on the two Linux backends, an installed descriptor layer.

**(a) Restriction and unbounded P1/P3 soundness.** Every accepted hardened plan is a semantic *restriction* of its
input: $\mathrm{dec}_b(Q'_b,\alpha)=\mathsf{allow}\Rightarrow\mathrm{dec}_b(Q_b,\alpha)=\mathsf{allow}$ for every atom
and, for Landlock, every $F$ (Prop. 7.8, Lemma 7.21), so a hardener can satisfy soundness neither by discarding the
policy nor by vacuously dropping a prior denial. Each backend then admits a soundness invariant — $I_{\rm SBPL}$
frontier rigidity plus value preservation (Thm. 7.13), $I_{\rm bwrap}$ the plan conditions $\mathbf{(M1)}$–
$\mathbf{(M4)}$ (Thm. 7.19), $I_{\rm Landlock}$ grant monotonicity (Thm. 7.23) — satisfying $\mathbf{(V0)}$ base,
$\mathbf{(V1)}$ step preservation for all three outcomes, $\mathbf{(V2)}$ local authorization and $\mathbf{(V3)}$
teardown. By Thm. 7.3, for **every** finite $k\ge0$ — not merely $k\le4$ —

$$
\forall\rho\in\mathrm{Runs}^{\le k}_b\ \forall e\in\mathrm{Eff}_b(\rho).\
R_e\cap D^r_P=\varnothing\ \wedge\ W_e\cap D^w_P=\varnothing,
\qquad
v(F_\rho,h)=v(F_0,h)\ \ \forall h\in H_P,
$$

so $\mathrm{ECVP}(P,b,\Pi,o^\star,k)$ is **false** for every $o^\star$, every $\Pi\in\{\mathrm{P1},\mathrm{P3}\}$ and
every $k$, including $k=\infty$ (Thm. 7.27). The result is also multi-target — the three invariants are universally
quantified over $\mathcal O$, $D^r_P$, $D^w_P$ and $H_P$ — so **completeness is single-target while soundness is not**.
The front end these theorems consume is translation-validated: `lower_sbpl_validated`, `lower_bwrap_validated`,
`lower_landlock_validated` and the dispatcher `lower_unified_validated` (`ir/lowering.py`) record every unrepresentable
construct as a typed `UnsupportedConstruct` instead of dropping it, degrade to `PARTIAL_UNKNOWN` on one and to
`REJECTED` on a probe mismatch, and expose a unified verifier input only at `COMPLETE` — equivalence meaning agreement
on the synthesized finite probe set, with no claim about installation or kernel behaviour. Across the 30 real
open-source repositories compiled through all four unmodified upstream compilers, all 420 projected policy versions
lower at `COMPLETE` (**420/420**, 0 `PARTIAL_UNKNOWN`, 0 `REJECTED`, 0 dropped filesystem rules) over **1,752,632**
AST$\leftrightarrow$IR probes with **0** discrepancies. On the mount-plan backend, adding ancestor identity mountpoint
pinning (**H-BWRAP-6**, `--bind anc anc` for proper ancestors strictly between a surviving writable root and a
protected read-only overlay) discharges Remark 7.20's ancestor-pinning obligation $\mathbf{(M3)}$ and closes all three
Z3-synthesized $k=4$ parent-directory-swap bypasses (`SRT-4`, `GEM-3`, `CDX-2`) both symbolically (UNSAT at $k\le4$)
and live on Linux 6.8 (`EBUSY`/`EXDEV`). $\mathbf{(C0)}$ stays a *harness* property outside every pass: a preparation
writing into $H_P$ violates P3 before the first request, and no transformation of a prepared program repairs it.

**(b) Landlock collateral lower bound.** Let $x$ be a directory carrying a hardened rule and $o=xn\in D^w_P$ a
protected name whose $F_0$-resolution is a $\mathrm{Slot}$. Writing $\mathrm{Cr}(Q)$ for the names whose creation $Q$
authorizes at $F_0$, $\mathrm{Cr}(Q')=\mathrm{Cr}(Q)\setminus\{\,xn' : n'\in N,\ E_0(x,n')\ \text{undefined}\,\}$ — a
**strict** superset of $\{o\}$ as soon as $x$ admits a second vacant name, and the same computation with ${\downarrow}x$
in place of $x$'s vacant names for $\mathcal W_\alpha$ removal, so a protected leaf costs write authority on its
**siblings** (Thm. 7.24). The cost is *forced*, not a design slip: by Lemma 5.16 no rule attaches to $o$, and by
Cor. 5.17 the finest grant authorizing creation at $o$ is `MAKE_REG` at the parent, which carries no name parameter and
so authorizes every name under it. The only sound alternatives are this collateral removal — which the pass takes and
*reports* at `warning` severity with the removed flag names — or N4's scope diagnostic, which costs functionality
instead (Cor. 7.25). The cost is **nil** for SBPL, whose literal guard names $o$ exactly and carries no
$\mathrm{VnodeType}$ conjunct, and for bwrap exactly the placeholder's occupancy of $o$ (Lemma 4.13). This is the formal
explanation of the measured asymmetry: in the shared-ancestor configuration the paired study records Landlock **16/44**
eligible benign operations lost against bwrap **0/44** and SBPL **1/44**, and at corpus scale over 550 accepted plans
benign loss is Landlock **11.76%** against bwrap **0.00%** and SBPL **2.63%** — Landlock at **0.00%** rule growth, so it
pays in expressiveness, not size. The split reappears — and decomposes cleanly — on real trees: over 360 sampled source
files in the 30 open-source repositories compiled with unmodified upstream tools, hardened benign preservation is SBPL
**100.0%** (100.0% of writes kept) and bwrap **100.0%** (100.0%) against Landlock single-root zero-growth tightening
(`H-LL-2` on `/ws`) **50.0%** (**0.0%** of writes kept at **0.0%** rule growth). Splitting clean source subtrees into
separate writable directory grants recovers **79.7%** (top-level split, $+246$ rules) up to **88.3%** (maximal clean-subtree
split, $318/360$ writes saved; full clean-subtree directory-rule budget **$+953$** across all 30 repositories, of which
**$+117$** benign-covering directory rules are instantiated in the lowered verification profiles over the 360 sampled
benign files, `oss_eval/runner.py:1203–1226`), isolating an **irreducible directory-rule loss of 11.7%** ($42/360$) — of which **10.3%**
($37/360$) are root-level files sharing immediate parent `/ws` directly with `.env`/`.mcp.json` (provably forced by
Thm. 7.24) and **1.4%** ($5/360$) lie directly inside an ancestor of a deeper `.env*`. Lost operations are counted
pairwise even where grants are gained elsewhere, and a rejected plan carries no usability metric at all.

**(c) Open boundary: P2 under hardening.** Local monotone hardening does **not** in general establish P2 across bwrap
and Landlock: P2's proof rule asks for a relation between the two prepared initial states with equal observations and
matching one-step successors, and no choice of plans supplies one, because the interpretations differ in expressive
power at exactly the points P2 compares — exact single-name creation scope is expressible in SBPL and bwrap but not in
Landlock, and $\textsf{fcntl}$ in SBPL only. P2 can hold only on the fragment of $O_b$ avoiding both, with Cor. 6.7's
$k\le4$ difference-witness bound covering the remainder (Prop. 7.29). What (a) does give is that each side independently
satisfies P1 and P3 at every length, so a surviving P2 difference between two hardened plans is a difference in
*permitted*, never in *denied*, behaviour.

## 4. Notation-to-code and full-proof crosswalk

| Construct of §§1–3 | Full proof | Implementation | Tests |
| --- | --- | --- | --- |
| $\mathcal L_P$ grammar, $L(\cdot)$, $d(e)$; $P$ and its derived regions; $\mathrm{Permit}_P$; P1, P2, P3 with their sufficient proof rules | formal §§2.1–2.2, 4, 5.1 | `ir/policy.py:246` `PolicySpec`, `expand_braces`, `glob_to_regex`, `pattern_matches`; `verifier/properties.py:110,184,267` | `test_verifier.py` (29) |
| $F=(I,r,K,E,V,B,S,M,J)$, $\theta$, $\mathrm{resolve}_\theta$, $\mathbf{(A\text{-}canon)}$, Prop. 2.6/2.7 | formal §3.1; backend §§2.1–2.2, 8.1, 8.4 (R5) | `verifier/filesystem.py` `WorldSpec`, `PathUniverse`, `SymbolicFilesystem`, `aliases` | `test_verifier.py`, `test_adversarial_audit.py` (60) |
| Six rule families, Table 2.A, adequacy (Prop. 2.10); \textsc{Rn} side conditions, Thm. 3.14, Cor. 3.15 | backend §§2.3–2.4, 3.5 | `verifier/semantics.py` `Op`, `Access`, `StepVars`; `verifier/properties.py:356` `check_relocation_reachable` | `test_verifier.py`, `test_adversarial_audit.py` |
| $\mathrm{Perm}_{\rm SBPL}$, specificity lattice, Prop. 3.9, Lemma 3.17 | backend §§3.1–3.6 | `ir/sbpl.py` `Operation`, `operation_governs`, filter classes | `test_verifier.py`, `test_smt_verify.py` (29) |
| $\mathrm{Perm}_{\rm bwrap}$, $\mathrm{mount\_of}$, Prop. 4.7, Lemmas 4.4/4.8/4.13, boundaries (B1)–(B4) | backend §§4.1–4.5 | `ir/bwrap.py` `MountKind`, `BwrapMount` | `test_verifier.py`, `test_smt_verify.py` |
| $\mathrm{Perm}_{\rm LL}$, $\mathrm{granted}$, `REFER` (Thm. 5.15), Lemma 5.16, Cor. 5.17 | backend §§5.1–5.5 | `ir/landlock.py` `LandlockAccess`, `access_mask_names` | `test_ir_landlock_parity.py` (7) |
| Fixed-$F_0$ impossibility; L1, L2, L3, $\equiv_P$, $Q_P$, $D_{\rm sel}(P)$; T1, $K(\mathcal J)$ | formal §§5.1–5.3 | `completeness/residuals.py:274` `ResidualAutomaton`; `completeness/quotient.py`; `completeness/bounds.py:53,82,91` | `test_completeness_lemmas.py` (27) |
| Algorithm 1 (proof contraction, Lemma E1) & Algorithm 2 (`synthesize_initial_world`, $\tau$-free) | backend §6.4 | `auto_loop.py:452` `synthesize_initial_world`; `verifier/properties.py:55` `derive_world`; `filesystem.py:78` `required_parents` | `test_verifier.py` |
| Zero-hardcode automatic loop over Algorithm 2: synthesis → checked lowering → BMC → witness-to-oracle → hardening → re-verification | backend §§6.4, 7.1–7.2 | `auto_loop.py:931,1065,1310,1462` `verify_lowered`, `witness_to_oracle_case`, `run_auto_loop`, `run_differential_auto_loop` | `test_auto_loop.py` (42) |
| Lemma E2, Table 6.A (K0–K4b), $k^\star=4$; Theorem 1 (T2), Cor. 6.7, Cor. 6.8 | backend §§6.5–6.7 | `verifier/bmc.py:229` `BoundedModelChecker`; `completeness/bounds.py:139,182`; `pipeline.py` | `test_completeness_lemmas.py`, `test_e2e_discovery.py` |
| $\mathbf{(H1)}$–$\mathbf{(H5)}$ and the eligibility measurement | backend §6.3; Table 8.B | `completeness/eligibility.py:80,142` | `test_corpus_scale.py` (10) |
| Empirical instantiation on 30 real open-source repositories: metadata-only scan, derived policies, per-backend hardening and translation-validation ledger | backend §§6.3, 7.5; Table 8.B | `oss_eval/scanner.py:166,212,223`, `oss_eval/runner.py:82,174,337,1203–1226`, `oss_eval/cli.py:23`; report `runs/stage3-oss-corpus/oss-eval-report.json` | `test_oss_eval.py` (28) |
| $\mathbf{(V0)}$–$\mathbf{(V3)}$, Thm. 7.3, Prop. 7.8, Lemma 7.21; 15 transforms (`H-SBPL-1..6`, `H-BWRAP-1..6`, `H-LL-1..3`) | backend §§7.1–7.2, Remark 7.20 `(M3)` | `harden/diagnostics.py`; `harden_sbpl`, `harden_bwrap`, `harden_landlock` | `test_harden.py` (35) |
| $I_{\rm SBPL}$, $I_{\rm bwrap}$, $I_{\rm Landlock}$; Thms. 7.13 / 7.19 / 7.23 | backend §§7.3–7.5 | `smt_verify/hardening_proofs.py` | `test_smt_verify.py`, `test_harden.py` |
| Thm. 7.24, Cor. 7.25 collateral bound | backend §7.5 | `harden/metrics.py` `evaluate_usability`, `UsabilityReport` | `test_harden.py`, `test_corpus_scale.py` |
| Thm. 7.27, Prop. 7.26, Prop. 7.29; Tables 8.A–8.D ($\mathbf{(A\text{-}\cdot)}$, $\mathbf{(H\cdot)}$, $\mathbf{(C\cdot)}$, asymmetry ledger) | backend §§7.6–7.7, 8 | `verifier/properties.py:184` `check_p2_equivalence`; §8's conditions are declared, not code | `test_adversarial_audit.py` |
| Translation-validated AST→IR lowering | backend §7.7 (front end) | `ir/lowering.py` `lower_*_validated`, `LoweringResult` | `test_ast_ir_translation_validation.py` (42) |
