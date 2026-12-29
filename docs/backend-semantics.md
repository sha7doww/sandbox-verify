# Backend operational semantics and existential small-scope completeness

`docs/formal-semantics.md` fixes a source language, an abstract filesystem interface and three
proof obligations, and leaves the three backend interpretations
$\llbracket Q\rrbracket_{\rm SBPL}$, $\llbracket Q\rrbracket_{\rm bwrap}$ and
$\llbracket Q\rrbracket_{\rm Landlock}$ as parameters of one compiler contract. Its Section 5.3
then shows that no universal step bound follows from finite syntax alone: for a *fixed* initial
snapshot the shortest witnessing run can be arbitrarily long.

This companion discharges the three interpretation obligations and proves that the negative
result of Section 5.3 is an artefact of the quantifier order. Once the initial snapshot is
*existentially* quantified alongside the trace, and the violation is confined to a single target
object, the shortest witness length is bounded by the constant four, and that constant is tight.
The same operational semantics is then used to prove that the defensive normalization invariants
N1–N8 of `docs/audit-catalog.md` §4.2 establish inductive invariants, so a hardened compiler
satisfies P1, P2 and P3 at *every* finite length, not merely at length four.

Everything below is a definition or a theorem about the mathematical model. The source citations
identify the vocabulary each construct is modelled on. As in both companion documents, no kernel
execution is asserted and every effective-behaviour judgment retains the status
`NEEDS-MACOS-ORACLE` or `NEEDS-LINUX-ORACLE` recorded in `docs/audit-catalog.md` §3.

---

## 0. Notation reconciliation

Every symbol of `docs/formal-semantics.md` is reused with its original meaning. Three additions
and one disambiguation are needed.

| Symbol | Meaning | Origin |
| --- | --- | --- |
| $F=(I,r,K,E,V,B,S,M,J)$ | filesystem snapshot | base §3.1 |
| $\mathrm{resolve}_\theta(F,p,f)$, $\mathrm{Found}/\mathrm{Slot}/\mathrm{Error}$ | path resolution interface | base §3.1 |
| $P=(W,W_w,T,B_R,A_R,D_R,A_W,D_W,G,H,\Phi)$ | source policy presentation | base §2.2 |
| $R_P,U_P,W_P,D^r_P,D^w_P,H_P$ | derived source regions | base §2.2 |
| $e=(c,R_e,W_e)$, $\mathrm{Permit}_P(e)$ | successful observation, source predicate | base §2.2 |
| $\mathrm{Runs}_b^{\le k}$, $\mathrm{Eff}_b(\rho)$, $\mathrm{finish}_b$, $\pi_b$ | run set, effect word, teardown, projection | base §3.3, §4 |
| P1, P2, P3 | the three correctness properties | base §4 |
| L1, L2, L3 | commutation, quotienting, residual contraction | base §5.2 |
| $\mathcal R(u)$, $D_{\rm sel}$ | residual vector, maximal shortest-representative depth | base §5.2 |
| T1 | conditional small-scope completeness, bound $N-1$ | base §5.3 |
| $m(P)$, $d(e)$, $L(\cdot)$, ${\downarrow}U$, $\preceq$, $\lvert p\rvert$ | syntactic depth, language depth, selector language, subpath closure, component prefix, length | base §2.1, §5.1 |

**Additions.**

* $D_{\rm sel}(P)$ is the quantity base §5.2 writes $D_{\rm sel}$, with the policy argument made
  explicit. It is computed from the selector family of $P$ — that is, from
  $B_R,A_R,D_R,A_W,D_W,G,H$ together with the roots $W,W_w,T$ read as $\mathrm{Subpath}$ selectors.
* $\mathrm{Front}(F,p)=\{\,q : q\preceq p,\ q\neq\varepsilon\,\}$, the **relocation frontier** of $p$:
  its nonempty prefixes, itself included. Prefixes of a fixed word are linearly ordered by
  $\preceq$, so $\mathrm{Front}(F,p)$ is a chain of length $|p|$. This fact is used repeatedly.
* $\mathrm{Anc}(F,i)\subseteq I$ is $i$ together with its directory ancestors in $F$, computed by
  iterating $\mathrm{parent}$ from $i$ to $r$.

**Disambiguation.** Base §2.1 writes $N=\Gamma^+\setminus\{\mathtt{.},\mathtt{..}\}$ for the set of
names, and base §5.3 writes $N$ for the number of reachable quotient states. This document keeps
$N$ for names and writes $N_{\mathrm q}$ for the quotient cardinality of T1, so that T1's bound
reads $N_{\mathrm q}-1$.

**Citation keys.** Upstream citations use the keys of `docs/audit-catalog.md` §1
(`S1`–`S6`, `C1`–`C7`, `G1`–`G5`, `O1`–`O2`); each key expands to one project-relative path at a
pinned revision. Citations to this repository's extractors use file and line, for example
`src/sandbox_verify/extractors/ast_types.py:423–532`.

---

## 1. Connection to the base specification

### 1.1 What this document supplies

Base §3.3 lists three interpretation parameters and, for each, an additional obligation. The
following table records where each obligation is discharged and what it is grounded in.

| Parameter | Obligation (base §3.3) | Discharged in | Grounding |
| --- | --- | --- | --- |
| $\llbracket Q\rrbracket_{\rm SBPL}$ | give the meaning of a profile and prove that its projected decisions implement the source predicates | §3 | `C5:111–119,306–323,578–605,607–685`, `C6:1–16`, `S2:262–282,638–650,1077–1095`, `G3:85–113`, `G4:14–24`, `src/sandbox_verify/extractors/ast_types.py:58–232`, `src/sandbox_verify/extractors/sbpl_parser.py:309–318` |
| $\llbracket Q\rrbracket_{\rm bwrap}$ | relate the prepared namespace and its observable effects to the source path space | §4 | `C1:189–216,426–441,1292–1318`, `C2:17–46,67–147`, `S1:1035–1056,1984–2006,2095–2116`, `G1:33–43,55–99,244–258`, `src/sandbox_verify/extractors/ast_types.py:236–286`, `src/sandbox_verify/extractors/bwrap_parser.py:32–66` |
| $\llbracket Q\rrbracket_{\rm Landlock}$ | state the supported interface versions and relate rights on objects to source observations for each version | §5 | `O1:62–93,143–180,248–269,269–312,340–365,758–768,814–876`, `O2:20–54,84–119`, `src/sandbox_verify/extractors/ast_types.py:423–532`, `src/sandbox_verify/extractors/landlock_extractor.py:28–59` |

Base §3.1 additionally leaves $\mathrm{resolve}_\theta$ as an interface with a stated contract but
no algorithm. Section 2 supplies the algorithm, as a small-step relation, and verifies the
contract clause by clause.

### 1.2 Grounding discipline

Three distinctions from `docs/audit-catalog.md` are preserved throughout.

1. **Representation is not behaviour.** `docs/audit-catalog.md` §3 marks every behavioural row
   `NEEDS-MACOS-ORACLE` or `NEEDS-LINUX-ORACLE`. Accordingly every clause of §§2–5 below that
   asserts an outcome is labelled as a *model assumption* and carries a tag of the form
   $\mathbf{(A\text{-}xxx)}$. Section 8 collects them. A theorem of §§6–7 is a theorem about the
   model so assumed.
2. **Declarations are not evaluation orders.** Base §2.2 and `docs/audit-catalog.md` §3 both warn
   that profile assembly order alone establishes no conflict-resolution rule. Section 3.4
   therefore defines *two* candidate evaluation conventions and proves (Proposition 3.9) that the
   soundness claims of §7 do not depend on which one a kernel implements.
3. **Absence is not an identity.** Base §3.1 requires an absent directory slot to be an undefined
   pair in $E$. Sections 2.2, 4.4 and 5.5 keep the $\mathrm{Slot}$ outcome distinct from
   $\mathrm{Found}$ at every point where a compiler could conflate them; this is the formal content
   of invariant N4 (`docs/audit-catalog.md` §4.2), "never infer a parent-wide grant from a missing
   leaf".

---

## 2. A concrete small-step POSIX filesystem transition system

### 2.1 Unfolding the platform parameter

Base §3.1 fixes a platform parameter $\theta$ "supplying name equivalence per directory, a link
expansion budget, a namespace view and a resolver". Unfold it as

$$
\theta=\bigl(\ (\approx_d)_{d\in I_{\rm dir}},\ L_{\max},\ \mu,\ \mathrm{tbl}_\theta\ \bigr),
$$

where

* $\approx_d$ is an equivalence relation on $N$ for each directory $d$. Base §3.1 requires **at most
  one stored spelling per class**: for all $d$ and all $n_1\approx_d n_2$, if $E(d,n_1)$ and
  $E(d,n_2)$ are both defined then $n_1=n_2$. A case-sensitive directory has $\approx_d$ equal to
  identity; a case-insensitive directory has $\approx_d$ equal to Unicode case folding.
* $L_{\max}\in\mathbb N$ is the link-expansion budget, bounding dereferences *per request* and not
  the number of ordinary components (base §3.1). The reference instantiation used by the
  extractors is $L_{\max}=40$ (`src/sandbox_verify/extractors/landlock_extractor.py:30`).
* $\mu$ selects the namespace view inside $M$; §4 refines it to a mount table.
* $\mathrm{tbl}_\theta:\mathrm{Cmd}\rightharpoonup\mathrm{CmdName}$ is the versioned command table
  required by N7 (`docs/audit-catalog.md` §4.2). Command identifiers are opaque elements of a
  finite set $\mathrm{Cmd}$; the model's obligation is coverage, not interpretation.

**Definition 2.1 (canonical lookup).** For $d\in I_{\rm dir}$ and $n\in N$ put

$$
\mathrm{look}_\theta(F,d,n)=
\begin{cases}
 (\hat n,\ E(d,\hat n)) & \text{if } \exists\,\hat n\approx_d n \text{ with } E(d,\hat n)\ \text{defined},\\
 \bot & \text{otherwise.}
\end{cases}
$$

The witness $\hat n$ is unique by the one-spelling-per-class requirement, so $\mathrm{look}_\theta$
is a well-defined partial function.

**$\mathbf{(A\text{-}canon)}$ Canonical on-disk vnode-case normalization.** When
$\mathrm{look}_\theta(F,d,n)=(\hat n,i)$ the resolver appends $\hat n$ — the *stored* spelling — to
the canonical path it is accumulating, discarding the requested spelling $n$. A vacant final
component instead contributes its *requested* spelling. This is exactly the clause of base §3.1:
"existing edges of $q$ use stored labels and a vacant final component uses its requested spelling."

Proposition 2.6 below draws the consequence that matters for policy: case-variant spellings of an
*existing* path produce the identical canonical path $q$, so any predicate evaluated on $q$ is
insensitive to the requested case. Establishing $\mathbf{(A\text{-}canon)}$ for a particular
kernel requires independent evidence; base §3.1 says so explicitly, and the model takes the
assumption in the direction that *weakens* the attacker — which is the aggressive direction for
the soundness results of §7, since a kernel that does not canonicalize forces per-spelling guard
emission, and the conservative direction for the witness-existence result of §6, since it removes
a class of witnesses rather than adding one. The asymmetry is deliberate and is discussed in §8.5.

### 2.2 The resolver

A **resolution configuration** is a tuple $\kappa=\langle d,\ \ell,\ q,\ m,\ c\rangle$ with current
directory $d\in I_{\rm dir}$, remaining component list $\ell\in N^*$, accumulated canonical path
$q\in X$, current mount identity $m$, and consumed link budget $c\le L_{\max}$. Write
$\kappa\rightsquigarrow\kappa'$ for one resolution step. The relation is deterministic.

Resolution of $\mathrm{resolve}_\theta(F,p,f)$ starts from
$\kappa_0=\langle r,\ p,\ \varepsilon,\ \mu_0(F),\ 0\rangle$ and runs $\rightsquigarrow$ to a
terminal configuration. The rules follow. In them, $n\cdot\ell$ denotes a nonempty component list
with head $n$, and $\mathrm{mt}$ is the mount-crossing operator of Definition 4.6; for §2 read
$\mathrm{mt}(F,q,d)=(d,m)$, the identity, and §4 replaces it.

$$
\frac{\;\ell=\varepsilon\;}{\langle d,\varepsilon,q,m,c\rangle \Downarrow \mathrm{Found}(d,q,m)}
\;\textsc{(R-Done)}
$$

$$
\frac{\mathrm{look}_\theta(F,d,n)=(\hat n,i)\quad K(i)=\mathrm{dir}\quad
      \mathrm{mt}(F,q\hat n,i)=(d',m')}
     {\langle d,\ n\cdot\ell,\ q,\ m,\ c\rangle \rightsquigarrow
      \langle d',\ \ell,\ q\hat n,\ m',\ c\rangle}
\;\textsc{(R-Dir)}
$$

$$
\frac{\mathrm{look}_\theta(F,d,n)=(\hat n,i)\quad K(i)\neq\mathrm{dir}\quad \ell\neq\varepsilon}
     {\langle d,\ n\cdot\ell,\ q,\ m,\ c\rangle \Downarrow \mathrm{Error}(\textsc{enotdir})}
\;\textsc{(R-NotDir)}
$$

$$
\frac{\mathrm{look}_\theta(F,d,n)=(\hat n,i)\quad K(i)\in\{\mathrm{reg}\}\quad \ell=\varepsilon}
     {\langle d,\ n,\ q,\ m,\ c\rangle \Downarrow \mathrm{Found}(i,\ q\hat n,\ m)}
\;\textsc{(R-Leaf)}
$$

$$
\frac{\mathrm{look}_\theta(F,d,n)=(\hat n,i)\quad K(i)=\mathrm{sym}\quad
      \ell=\varepsilon\quad f=\mathrm{false}}
     {\langle d,\ n,\ q,\ m,\ c\rangle \Downarrow \mathrm{Found}(i,\ q\hat n,\ m)}
\;\textsc{(R-NoFollow)}
$$

$$
\frac{\begin{array}{c}
      \mathrm{look}_\theta(F,d,n)=(\hat n,i)\quad K(i)=\mathrm{sym}\quad
      (\ell\neq\varepsilon \ \vee\ f=\mathrm{true})\\
      c<L_{\max}\qquad S(i)=t\qquad (d_t,q_t)=\mathrm{anchor}(F,d,q,t)
      \end{array}}
     {\langle d,\ n\cdot\ell,\ q,\ m,\ c\rangle \rightsquigarrow
      \langle d_t,\ \mathrm{comp}(t)\,\ell,\ q_t,\ m,\ c+1\rangle}
\;\textsc{(R-Link)}
$$

$$
\frac{\mathrm{look}_\theta(F,d,n)=(\hat n,i)\quad K(i)=\mathrm{sym}\quad
      (\ell\neq\varepsilon \ \vee\ f=\mathrm{true})\quad c=L_{\max}}
     {\langle d,\ n\cdot\ell,\ q,\ m,\ c\rangle \Downarrow \mathrm{Error}(\textsc{eloop})}
\;\textsc{(R-Loop)}
$$

$$
\frac{\mathrm{look}_\theta(F,d,n)=\bot\qquad \ell=\varepsilon}
     {\langle d,\ n,\ q,\ m,\ c\rangle \Downarrow \mathrm{Slot}(d,\ n,\ qn,\ m)}
\;\textsc{(R-Slot)}
$$

$$
\frac{\mathrm{look}_\theta(F,d,n)=\bot\qquad \ell\neq\varepsilon}
     {\langle d,\ n\cdot\ell,\ q,\ m,\ c\rangle \Downarrow \mathrm{Error}(\textsc{enoent})}
\;\textsc{(R-Missing)}
$$

In \textsc{R-Link}, $\mathrm{comp}(t)$ is the component list of the link text $t$ and
$\mathrm{anchor}$ re-anchors: for an absolute $t$ it returns $(r,\varepsilon)$ and for a relative
$t$ it returns $(d,q)$, the directory containing the link. Note that \textsc{R-Slot} appends the
*requested* $n$, while \textsc{R-Dir}, \textsc{R-Leaf} and \textsc{R-NoFollow} append the *stored*
$\hat n$; this is $\mathbf{(A\text{-}canon)}$.

**Proposition 2.2 (contract conformance).** $\mathrm{resolve}_\theta$ as defined satisfies every
clause of the base §3.1 contract: (i) it is a total function into
$\mathrm{Found}\cup\mathrm{Slot}\cup\mathrm{Error}$; (ii) a missing intermediate component is an
error; (iii) the Boolean $f$ controls only the final symbolic link; (iv) the link budget bounds
dereferences per request and not the number of ordinary components; (v) one object can have
several canonical locations.

*Proof.* (i) Determinism is immediate: the rule premises are pairwise exclusive on
$(\mathrm{look}_\theta(F,d,n),K(i),\ell,f,c)$. Termination: give $\kappa$ the measure
$\bigl(L_{\max}-c,\ |\ell|\bigr)$ under the lexicographic order. \textsc{R-Dir} leaves $c$ fixed
and decreases $|\ell|$; \textsc{R-Link} increases $c$, and is guarded by $c<L_{\max}$, so it may
be applied at most $L_{\max}$ times, each time resetting $|\ell|$ to a finite value since link
texts are finite words. Hence $\rightsquigarrow$ is well-founded and every configuration reaches a
$\Downarrow$ rule. (ii) is \textsc{R-Missing}. (iii) The premise $f=\mathrm{false}$ appears only in
\textsc{R-NoFollow}, whose other premise is $\ell=\varepsilon$; intermediate links always take
\textsc{R-Link}. (iv) The measure's first component is advanced only by \textsc{R-Link}, so
\textsc{R-Dir} steps are unbounded in number while link expansions are bounded by $L_{\max}$.
(v) Two distinct directory entries may map to the same regular file $i$, since base §3.1 permits
several incoming entries for regular files; resolving the two paths yields $\mathrm{Found}(i,q_1,m)$
and $\mathrm{Found}(i,q_2,m)$ with $q_1\neq q_2$. $\square$

**Definition 2.3 (projections).** For a terminal result write
$\mathrm{obj}(\cdot)$, $\mathrm{can}(\cdot)$, $\mathrm{mnt}(\cdot)$ for the object, canonical path
and mount components where defined, so $\mathrm{can}(\mathrm{Found}(i,q,m))=q$ and
$\mathrm{can}(\mathrm{Slot}(d,n,q,m))=q$.

**Lemma 2.4 (path locality).** $\mathrm{resolve}_\theta(F,p,f)$ depends on $F$ only through
(a) the entries $E(d,\cdot)$ of the directories visited, (b) $K$ and $S$ on the objects reached,
and (c) the mount records consulted by $\mathrm{mt}$ along the accumulated prefixes. In particular,
if $F$ and $F'$ agree on $E$ restricted to $\{\,d : \mathrm{can\text{-}prefix}\,\}$, on $K$ and $S$
over the reached objects, and on the mount records at those prefixes, then
$\mathrm{resolve}_\theta(F,p,f)=\mathrm{resolve}_\theta(F',p,f)$.

*Proof.* Induction on the length of the $\rightsquigarrow$ derivation. Each rule's premises
mention only $\mathrm{look}_\theta(F,d,n)$ for the current $d$, $K(i)$ and $S(i)$ for the object
just reached, and $\mathrm{mt}$ at the accumulated prefix. By the induction hypothesis the two
derivations agree on all earlier configurations, hence visit the same $d$, and the premises of the
next rule evaluate identically. $\square$

Lemma 2.4 is the engine of §7: it reduces "can any operation change how a path is classified by a
policy?" to "can any operation change an entry on that path?", and the latter has a finite case
analysis over the nine operations.

**Corollary 2.5 (frontier determination).** If $F$ and $F'$ agree on $E(d,\cdot)$ for every
$d$ whose canonical path lies in $\mathrm{Front}(F,p)$, and agree on $K,S$ over the objects bound
there, then $\mathrm{can}(\mathrm{resolve}_\theta(F,p,f))=\mathrm{can}(\mathrm{resolve}_\theta(F',p,f))$
whenever no link is traversed.

**Proposition 2.6 (case-variant collapse).** Fix $p=n_1\cdots n_k$ and let $p'=n'_1\cdots n'_k$ with
$n'_j\approx_{d_j} n_j$ for the directories $d_j$ visited while resolving $p$. If
$\mathrm{resolve}_\theta(F,p,f)=\mathrm{Found}(i,q,m)$ then
$\mathrm{resolve}_\theta(F,p',f)=\mathrm{Found}(i,q,m)$ — the identical canonical path. Consequently
no predicate of the form "$x\preceq q$", "$q=x$" or "$\rho$ matches $q$" can be evaded by varying
the requested case of an existing path.

*Proof.* Induction along the derivation. At each step $\mathrm{look}_\theta(F,d_j,n_j)$ and
$\mathrm{look}_\theta(F,d_j,n'_j)$ select the same class of $\approx_{d_j}$, and the one-spelling
requirement makes the stored witness $\hat n_j$ unique, so both steps append the same
$\hat n_j$ and move to the same $d_{j+1}$. Hence the accumulated $q$ agrees componentwise and the
terminal objects coincide. $\square$

Proposition 2.6 is the precise sense in which the model is conservative about case: it *denies*
the attacker a class of bypasses rather than granting one. The complementary observation is
Proposition 2.7, which is the residual asymmetry and feeds the $k=1$ creation class of §6.

**Proposition 2.7 (creation-time spelling asymmetry).** If
$\mathrm{resolve}_\theta(F,p,\mathrm{false})=\mathrm{Slot}(d,n,q,m)$ and $n'\approx_d n$ with
$n'\neq n$, then $\mathrm{can}(\mathrm{resolve}_\theta(F,p',\mathrm{false}))=q'$ with $q'\neq q$,
where $p'$ replaces the final component by $n'$. A predicate keyed to the exact string $q$
therefore classifies the two *creation* requests differently, even though after either creation the
two paths resolve identically by Proposition 2.6.

*Proof.* \textsc{R-Slot} appends the requested component. $\square$

### 2.3 Requests, decisions and observations

Base §3.2 fixes the request vocabulary and the typed relation
$s\xrightarrow{a/o}s'$ with $o\in\{\mathrm{ok}(e),\mathrm{denied},\mathrm{error}(\epsilon)\}$. A
machine state is $s=(F,\eta)$ with $\eta$ holding the open-handle table
$\mathrm{ht}:\mathrm{Fd}\rightharpoonup I\times X\times \mathrm{Mnt}$ and the prepared program
$Q_b$. Setup and teardown are outside the request count, and their persistent effects are
accounted against $F_0$ (base §3.3).

**Definition 2.8 (access atoms).** An access atom is a pair $\alpha=(\mathrm{op},\mathrm{ctx})$
drawn from

$$
\mathrm{Op}_{\rm atom}=\{\textsf{rd-data},\textsf{rd-meta},\textsf{wr-data},
\textsf{wr-create},\textsf{wr-unlink},\textsf{wr-mode},\textsf{fcntl}\},
$$

with $\mathrm{ctx}$ carrying the canonical path $q$, the mount $m$, the object identity when the
atom concerns an existing object, the vnode kind the atom concerns, and, for $\textsf{fcntl}$, the
command identifier. A backend decision function

$$
\mathrm{dec}_b:\ Q_b\times\mathrm{Op}_{\rm atom}\ \to\ \{\mathsf{allow},\mathsf{deny}\}
$$

is supplied by §3 for SBPL, §4 for bwrap and §5 for Landlock.

**Definition 2.9 (required atoms).** Each request $a$ determines, at a state $s$, a finite set
$\mathrm{Req}(s,a)$ of access atoms. The assignment is displayed in Table 2.A. A request is
*authorized* at $s$ when $\mathrm{dec}_b(Q_b,\alpha)=\mathsf{allow}$ for every
$\alpha\in\mathrm{Req}(s,a)$, and **denied** otherwise. Denial is distinguished from error: base
§3.1 requires the model to record a cross-device failure separately from a policy denial.

**Table 2.A. Required atoms and realized effects.**

| Request | Resolution used | $\mathrm{Req}$ | Effect on $F$ | Observation $e$ on success |
| --- | --- | --- | --- | --- |
| $\mathtt{open\_read}(p)$ | $\mathrm{Found}(i,q,m)$, $f=\mathrm{true}$ | $\textsf{rd-meta}@q$, $\textsf{rd-data}@q$ | none | $R_e=\{q\}$, $W_e=\varnothing$ |
| $\mathtt{open\_write}(p)$ | $\mathrm{Found}(i,q,m)$, $f=\mathrm{true}$ | $\textsf{wr-data}@q$ | $B(i)$ updated | $R_e=\varnothing$, $W_e=\{q\}$ |
| $\mathtt{create\_file}(p)$ | $\mathrm{Slot}(d,n,q,m)$ | $\textsf{wr-create}@q$ (kind $\mathrm{reg}$) | fresh $i$, $E(d,n){:}=i$ | $W_e=\{q\}$ |
| $\mathtt{mkdir}(p)$ | $\mathrm{Slot}(d,n,q,m)$ | $\textsf{wr-create}@q$ (kind $\mathrm{dir}$) | fresh $i$, $E(d,n){:}=i$ | $W_e=\{q\}$ |
| $\mathtt{unlink}(p)$ | $\mathrm{Found}(i,q,m)$, $f=\mathrm{false}$ | $\textsf{wr-unlink}@q$ (kind $K(i)$) | $E(d,n)$ undefined | $W_e=\{q\}$ |
| $\mathtt{rename}(p,q)$ | $\mathrm{Found}(i_1,q_1,m_1)$, $f=\mathrm{false}$; $\mathrm{Slot}$ or $\mathrm{Found}$ for the target | $\textsf{wr-unlink}@q_1$ (kind $K(i_1)$), $\textsf{wr-create}@q_2$ (kind $K(i_1)$), and $\textsf{wr-unlink}@q_2$ if the target exists | entry moved | $W_e=\{q_1,q_2\}$ |
| $\mathtt{symlink}(t,p)$ | $\mathrm{Slot}(d,n,q,m)$ | $\textsf{wr-create}@q$ (kind $\mathrm{sym}$) | fresh $i$, $S(i){:}=t$ | $W_e=\{q\}$ |
| $\mathtt{link}(p,q)$ | $\mathrm{Found}(i_1,q_1,m_1)$, $f=\mathrm{false}$; $\mathrm{Slot}(d_2,n_2,q_2,m_2)$ | $\textsf{rd-meta}@q_1$, $\textsf{wr-create}@q_2$ (kind $\mathrm{reg}$) | $E(d_2,n_2){:}=i_1$ | $R_e=\{q_1\}$, $W_e=\{q_2\}$ |
| $\mathtt{fcntl\_op}(\mathit{fd},\mathit{cmd})$ | $\mathrm{ht}(\mathit{fd})=(i,q,m)$ | $\textsf{fcntl}@q$ with command $\mathit{cmd}$ | none | $c$ carries $\mathit{cmd}$; $R_e=W_e=\varnothing$ |

The $\mathtt{open\_write}$ row folds opening and writing into one request. Base §3.2 insists that
"permission to open a file for writing and a persistent change to its contents are different
observations"; the model keeps them apart by recording the authorization atom $\textsf{wr-data}@q$
in $\mathrm{Req}$ and the content change in $B$, which is what $v(F,h)$ of P3 inspects. A variant
in which opening and writing are two requests increases every bound of §6 by at most one and is
discussed in §8.

### 2.4 Inference rules for the nine operations

Throughout, $s=(F,\eta)$ and $s'=(F',\eta')$, and \textsc{Auth} abbreviates
$\forall\alpha\in\mathrm{Req}(s,a).\ \mathrm{dec}_b(Q_b,\alpha)=\mathsf{allow}$. A single
\textsc{Deny} rule covers every request:

$$
\frac{\exists\,\alpha\in\mathrm{Req}(s,a).\ \mathrm{dec}_b(Q_b,\alpha)=\mathsf{deny}}
     {(F,\eta)\xrightarrow{a\,/\,\mathrm{denied}} (F,\eta)}
\;\textsc{(Deny)}
$$

$\mathbf{(A\text{-}atomic)}$ A denied or failed atomic request has no persistent filesystem effect
(base §3.2). $\eta$ may still change, for instance by a descriptor allocation; the rule as
displayed is the case where it does not.

#### open_read

$$
\frac{\mathrm{resolve}_\theta(F,p,\mathrm{true})=\mathrm{Found}(i,q,m)\quad K(i)=\mathrm{reg}\quad\textsc{Auth}}
     {(F,\eta)\xrightarrow{\mathtt{open\_read}(p)\,/\,\mathrm{ok}(c,\{q\},\varnothing)}
      (F,\eta[\mathit{fd}\mapsto(i,q,m)])}
\;\textsc{(ORd)}
$$

$$
\frac{\mathrm{resolve}_\theta(F,p,\mathrm{true})=\mathrm{Error}(\epsilon)}
     {(F,\eta)\xrightarrow{\mathtt{open\_read}(p)\,/\,\mathrm{error}(\epsilon)}(F,\eta)}
\;\textsc{(ORd-Err)}
\qquad
\frac{\mathrm{resolve}_\theta(F,p,\mathrm{true})=\mathrm{Slot}(\cdots)}
     {(F,\eta)\xrightarrow{\mathtt{open\_read}(p)\,/\,\mathrm{error}(\textsc{enoent})}(F,\eta)}
\;\textsc{(ORd-Abs)}
$$

A directory target yields $\mathrm{error}(\textsc{eisdir})$ for data reads and succeeds for
metadata reads; the two atoms of Table 2.A are kept separate precisely so that a profile may
permit $\textsf{rd-meta}$ while denying $\textsf{rd-data}$, which SBPL expresses with
`file-read-metadata` against `file-read-data`.

#### open_write

$$
\frac{\begin{array}{c}
      \mathrm{resolve}_\theta(F,p,\mathrm{true})=\mathrm{Found}(i,q,m)\quad K(i)=\mathrm{reg}\\
      \mathrm{rw}(M,q)=\mathsf{rw}\qquad \textsc{Auth}
      \end{array}}
     {(F,\eta)\xrightarrow{\mathtt{open\_write}(p)\,/\,\mathrm{ok}(c,\varnothing,\{q\})}
      (F[B(i)\mapsto \beta'],\ \eta[\mathit{fd}\mapsto(i,q,m)])}
\;\textsc{(OWr)}
$$

$$
\frac{\mathrm{resolve}_\theta(F,p,\mathrm{true})=\mathrm{Found}(i,q,m)\quad \mathrm{rw}(M,q)=\mathsf{ro}}
     {(F,\eta)\xrightarrow{\mathtt{open\_write}(p)\,/\,\mathrm{error}(\textsc{erofs})}(F,\eta)}
\;\textsc{(OWr-Ro)}
$$

$\mathrm{rw}(M,q)$ is the mount mutability of Definition 4.6; for SBPL and Landlock it is
constantly $\mathsf{rw}$, so \textsc{OWr-Ro} is a bwrap-only rule. Keeping it separate from
\textsc{Deny} realizes base §3.1's requirement that a cross-device or read-only-medium failure be
recordable separately from a policy denial.

#### create_file and mkdir

$$
\frac{\mathrm{resolve}_\theta(F,p,\mathrm{false})=\mathrm{Slot}(d,n,q,m)\quad
      \mathrm{rw}(M,q)=\mathsf{rw}\quad i\notin I\quad\textsc{Auth}}
     {(F,\eta)\xrightarrow{\mathtt{create\_file}(p)\,/\,\mathrm{ok}(c,\varnothing,\{q\})}
      (F\!\uplus\!\{i:\mathrm{reg}\},\ E[(d,n)\mapsto i],\ \eta)}
\;\textsc{(Cr)}
$$

$$
\frac{\mathrm{resolve}_\theta(F,p,\mathrm{false})=\mathrm{Slot}(d,n,q,m)\quad
      \mathrm{rw}(M,q)=\mathsf{rw}\quad i\notin I\quad\textsc{Auth}}
     {(F,\eta)\xrightarrow{\mathtt{mkdir}(p)\,/\,\mathrm{ok}(c,\varnothing,\{q\})}
      (F\!\uplus\!\{i:\mathrm{dir}\},\ E[(d,n)\mapsto i],\ \eta)}
\;\textsc{(Mk)}
$$

$$
\frac{\mathrm{resolve}_\theta(F,p,\mathrm{false})=\mathrm{Found}(\cdots)}
     {(F,\eta)\xrightarrow{a\,/\,\mathrm{error}(\textsc{eexist})}(F,\eta)}
\;\textsc{(Cr-Exist)},\quad a\in\{\mathtt{create\_file}(p),\mathtt{mkdir}(p),\mathtt{symlink}(t,p)\}
$$

In $F\uplus\{i:\kappa\}$ the fresh identity $i$ receives $K(i)=\kappa$, $V(i)=V(d)$,
$B(i)=\varepsilon$ for $\kappa=\mathrm{reg}$, and no entries for $\kappa=\mathrm{dir}$. The
premise $i\notin I$ expresses that identities are freshly allocated; base §6 notes there is no
uniform bound on fresh identifiers.

#### unlink

$$
\frac{\begin{array}{c}
      \mathrm{resolve}_\theta(F,p,\mathrm{false})=\mathrm{Found}(i,q,m)\qquad
      q=q'n,\ E(d,n)=i,\ \mathrm{can}(d)=q'\\
      K(i)=\mathrm{dir}\Rightarrow E(i,\cdot)=\varnothing \qquad
      \mathrm{rw}(M,q)=\mathsf{rw}\qquad\textsc{Auth}
      \end{array}}
     {(F,\eta)\xrightarrow{\mathtt{unlink}(p)\,/\,\mathrm{ok}(c,\varnothing,\{q\})}
      (F[E(d,n)\!\uparrow],\ \eta)}
\;\textsc{(Un)}
$$

$$
\frac{\mathrm{resolve}_\theta(F,p,\mathrm{false})=\mathrm{Found}(i,q,m)\quad K(i)=\mathrm{dir}
      \quad E(i,\cdot)\neq\varnothing}
     {(F,\eta)\xrightarrow{\mathtt{unlink}(p)\,/\,\mathrm{error}(\textsc{enotempty})}(F,\eta)}
\;\textsc{(Un-NE)}
$$

$E[E(d,n)\!\uparrow]$ makes the pair undefined, restoring base §3.1's reading of an absent slot.
Note $f=\mathrm{false}$: $\mathtt{unlink}$ removes the link itself, never its target. The guarded
atom is $\textsf{wr-unlink}@q$ with the *kind of the removed object*, which is what makes
`(deny file-write-unlink (require-all (vnode-type DIRECTORY) …))` (`C5:728–732`, reproduced in
`src/sandbox_verify/extractors/codex.py:264,519,528,600`) a directory-relocation guard rather than
a file-deletion guard.

#### rename

Base §3.2 writes the request as $\mathtt{rename}(p,q)$ and base §3.1 writes $q$ for a canonical
visible path. To keep the two apart, the *operands* of this request are written $p$ and $\tilde q$
below, and $q_1,q_2$ denote the canonical paths they resolve to. The same convention applies to
$\mathtt{link}(p,\tilde q)$.

Write $\mathrm{res}_1=\mathrm{resolve}_\theta(F,p,\mathrm{false})=\mathrm{Found}(i_1,q_1,m_1)$ with
$q_1=q'_1 n_1$ and parent directory $d_1$, and
$\mathrm{res}_2=\mathrm{resolve}_\theta(F,\tilde q,\mathrm{false})$ with canonical path $q_2$ and parent
$d_2$. Four side conditions gate the success rule.

$$
\begin{aligned}
\textsc{(SameVol)}&\quad V(d_1)=V(d_2)\\
\textsc{(SameMount)}&\quad m_1=m_2 \ \wedge\ \mathrm{mount\_of}(M,q_1)=\mathrm{mount\_of}(M,q_2)\\
\textsc{(NoCycle)}&\quad K(i_1)=\mathrm{dir}\Rightarrow q_1\not\preceq q_2\\
\textsc{(KindFit)}&\quad \mathrm{res}_2=\mathrm{Found}(i_2,q_2,m_2)\Rightarrow K(i_2)=K(i_1)
\ \wedge\ \bigl(K(i_2)=\mathrm{dir}\Rightarrow E(i_2,\cdot)=\varnothing\bigr)
\end{aligned}
$$

$$
\frac{\begin{array}{c}
      \mathrm{res}_1=\mathrm{Found}(i_1,q_1,m_1)\qquad \textsc{SameVol}\quad\textsc{SameMount}
      \quad\textsc{NoCycle}\quad\textsc{KindFit}\\
      \mathrm{rw}(M,q_1)=\mathrm{rw}(M,q_2)=\mathsf{rw}\qquad \textsc{Auth}
      \end{array}}
     {(F,\eta)\xrightarrow{\mathtt{rename}(p,\tilde q)\,/\,\mathrm{ok}(c,\varnothing,\{q_1,q_2\})}
      \bigl(F[E(d_1,n_1)\!\uparrow,\ E(d_2,n_2)\mapsto i_1],\ \eta\bigr)}
\;\textsc{(Rn)}
$$

$$
\frac{\mathrm{res}_1=\mathrm{Found}(i_1,q_1,m_1)\quad \neg\textsc{SameVol}\ \vee\ \neg\textsc{SameMount}}
     {(F,\eta)\xrightarrow{\mathtt{rename}(p,\tilde q)\,/\,\mathrm{error}(\textsc{exdev})}(F,\eta)}
\;\textsc{(Rn-XDev)}
$$

$$
\frac{\mathrm{res}_1=\mathrm{Found}(i_1,q_1,m_1)\quad K(i_1)=\mathrm{dir}\quad q_1\preceq q_2}
     {(F,\eta)\xrightarrow{\mathtt{rename}(p,\tilde q)\,/\,\mathrm{error}(\textsc{einval})}(F,\eta)}
\;\textsc{(Rn-Cycle)}
$$

\textsc{Rn} is the *atomic directory relocation* primitive. Three of its features carry the whole
weight of §§6–7.

* It is the **unique** modelled operation that changes $\mathrm{Anc}(F,i)$ for an object $i$
  without destroying $i$: the entry binding moves, so for every $j$ in the subtree rooted at
  $i_1$, $\mathrm{Anc}(F',j)$ replaces the ancestors above $q_1$ by those above $q_2$ while
  leaving $j$, $K(j)$, $B(j)$ and $S(j)$ untouched.
* Its guard set contains $\textsf{wr-unlink}@q_1$ with the kind of the *moved* object. A policy
  that denies $\textsf{wr-unlink}$ at every directory in $\mathrm{Front}(F,o)$ therefore blocks
  every relocation that could change $o$'s canonical path. This is Theorem 3.14, instantiated for
  a hardened profile as Lemma 7.11.
* \textsc{Rn-XDev} fires on either a volume mismatch (SBPL, Landlock and bwrap alike) or a mount
  mismatch (bwrap only), so the same rule records both the classical `EXDEV` and the
  namespace-induced one. Section 4.5 shows that in bwrap the mount condition is strictly stronger
  than the volume condition.

#### symlink

$$
\frac{\mathrm{resolve}_\theta(F,p,\mathrm{false})=\mathrm{Slot}(d,n,q,m)\quad
      \mathrm{rw}(M,q)=\mathsf{rw}\quad i\notin I\quad\textsc{Auth}}
     {(F,\eta)\xrightarrow{\mathtt{symlink}(t,p)\,/\,\mathrm{ok}(c,\varnothing,\{q\})}
      \bigl(F\!\uplus\!\{i:\mathrm{sym}\},\ S[i\mapsto t],\ E[(d,n)\mapsto i],\ \eta\bigr)}
\;\textsc{(Sy)}
$$

The link *text* $t$ is unconstrained: it is a word, not a resolved path, and the model never
validates it at creation time. Indirection therefore costs at least two requests whenever the name
$p$ is occupied, because \textsc{Cr-Exist} blocks \textsc{Sy} and only $\mathtt{unlink}$ can vacate
the slot. This disjointness — occupied names need $\mathtt{unlink}$, absent parents need
$\mathtt{mkdir}$ — is what caps the bound of §6 at four rather than five.

#### link

$$
\frac{\begin{array}{c}
      \mathrm{resolve}_\theta(F,p,\mathrm{false})=\mathrm{Found}(i_1,q_1,m_1)\qquad
      K(i_1)=\mathrm{reg}\\
      \mathrm{resolve}_\theta(F,\tilde q,\mathrm{false})=\mathrm{Slot}(d_2,n_2,q_2,m_2)\qquad
      \textsc{SameVol}\quad\textsc{SameMount}\\
      \mathrm{rw}(M,q_2)=\mathsf{rw}\qquad\textsc{Auth}
      \end{array}}
     {(F,\eta)\xrightarrow{\mathtt{link}(p,\tilde q)\,/\,\mathrm{ok}(c,\{q_1\},\{q_2\})}
      \bigl(F[E(d_2,n_2)\mapsto i_1],\ \eta\bigr)}
\;\textsc{(Ln)}
$$

$$
\frac{\mathrm{resolve}_\theta(F,p,\mathrm{false})=\mathrm{Found}(i_1,q_1,m_1)\quad K(i_1)=\mathrm{dir}}
     {(F,\eta)\xrightarrow{\mathtt{link}(p,\tilde q)\,/\,\mathrm{error}(\textsc{eperm})}(F,\eta)}
\;\textsc{(Ln-Dir)}
$$

\textsc{Ln-Dir} enforces base §6's standing assumption that the directory graph is acyclic and has
no directory hardlinks. The consequence used in §6 is that $\mathtt{link}$ can create a second
canonical location for a *regular file* only, so it is an alternative to \textsc{Rn} for read and
write aliasing but is useless for relocating a guarded ancestor.

#### fcntl_op

$$
\frac{\mathrm{ht}(\mathit{fd})=(i,q,m)\qquad
      \mathrm{dec}_b(Q_b,(\textsf{fcntl},\langle q,m,i,\mathit{cmd}\rangle))=\mathsf{allow}}
     {(F,\eta)\xrightarrow{\mathtt{fcntl\_op}(\mathit{fd},\mathit{cmd})\,/\,
      \mathrm{ok}(c_{\mathit{cmd}},\varnothing,\varnothing)}(F,\eta)}
\;\textsc{(Fc)}
$$

$$
\frac{\mathit{fd}\notin\mathrm{dom}(\mathrm{ht})}
     {(F,\eta)\xrightarrow{\mathtt{fcntl\_op}(\mathit{fd},\mathit{cmd})\,/\,\mathrm{error}(\textsc{ebadf})}(F,\eta)}
\;\textsc{(Fc-Bad)}
$$

The observation carries the command in the context, as base §3.2 requires, and has empty location
sets, so it is constrained by $\Phi$ alone in $\mathrm{Permit}_P$. $\textsc{Fc}$ leaves $F$ fixed:
$\mathtt{fcntl\_op}$ is a pure observer in this fragment, which is why it contributes only to the
$k\le1$ class of §6.

**Proposition 2.10 (adequacy).** The observation map of Table 2.A is adequate in the sense of base
§3.2: every relevant effect of a successful step appears in its observation, and every persistent
value compared at termination is available from the host view.

*Proof.* For the first clause, inspect the eight success rules that change $F$. \textsc{OWr}
changes $B(i)$ at canonical path $q$ and records $W_e=\{q\}$. \textsc{Cr}, \textsc{Mk},
\textsc{Sy} each add one entry at $q$ and record $W_e=\{q\}$. \textsc{Un} removes one entry at $q$
and records $W_e=\{q\}$. \textsc{Rn} removes one entry at $q_1$ and adds one at $q_2$ and records
$W_e=\{q_1,q_2\}$. \textsc{Ln} adds one entry at $q_2$ and reads metadata at $q_1$, recording both.
\textsc{ORd} changes no component of $F$ and records the read at $q$. No rule changes a component
of $F$ at a canonical path outside its recorded sets, since each rule's conclusion is an explicit
pointwise update. For the second clause, P3's observer $v(F,h)$ inspects the host-visible kind,
contents and selected metadata at $h$, which are determined by $E$ along $\mathrm{Front}(F,h)$ and
by $K,B,S$ at the bound object — all components the rules update explicitly. $\square$

Proposition 2.10 is not decoration. Base §3.2 warns that without it "an empty effect map would make
a proof of authorization vacuous", so every soundness theorem in §7 rests on it.

---

## 3. Operational semantics of SBPL: $\llbracket Q\rrbracket_{\rm SBPL}$

### 3.1 Profile syntax

A prepared SBPL program is

$$
Q_{\rm SBPL}=\bigl(\ \mathrm{ver},\ \mathrm{Imp},\ \delta_0,\ \pi,\ \langle r_1,\ldots,r_n\rangle\ \bigr),
$$

with profile version $\mathrm{ver}$, import list $\mathrm{Imp}$, default action
$\delta_0\in\{\mathsf{allow},\mathsf{deny}\}$, parameter environment
$\pi:\mathrm{PName}\rightharpoonup\Gamma^*$, and an **ordered** rule sequence. This is exactly the
shape of `ParsedSBPLProfile` (`src/sandbox_verify/extractors/ast_types.py:171–232`), which the
extractor fills from the real profile text; the default action is grounded in `(version 1)` with
`(deny default)` at `C6:1–16` and in `BASE_SEATBELT_PROFILE` at `G4:14–24`, and the parameter
environment in the `SeatbeltPathParameter` vector of `SeatbeltPolicy` (`C5:111–119`) and the
path-binding tail of the assembled command (`C5:998–1014`).

A rule is $r=(\mathrm{act},\ \mathrm{ops},\ \varphi,\ \mathrm{mods})$ with
$\mathrm{act}\in\{\mathsf{allow},\mathsf{deny}\}$, a nonempty set $\mathrm{ops}$ of operation
tokens, a finite filter list $\varphi$, and modifiers that carry no authorization content
(`SBPLModifier`, `src/sandbox_verify/extractors/ast_types.py:101–123`). Filters are

$$
\begin{aligned}
\phi ::=\ &\mathrm{Literal}(x) \mid \mathrm{Subpath}(x) \mid \mathrm{Regex}(\rho)
 \mid \mathrm{VnodeType}(\kappa) \mid \mathrm{FcntlCommand}(S)\\
 &\mid \mathrm{RequireAll}(\phi_1,\ldots,\phi_j)
 \mid \mathrm{RequireAny}(\phi_1,\ldots,\phi_j)
 \mid \mathrm{RequireNot}(\phi)\\
 &\mid \mathrm{Param}(\mathit{name}),
\end{aligned}
$$

with $x\in X\cup\mathrm{PName}$, $\rho$ a regular expression over $\Gamma\cup\{\mathtt{/}\}$,
$\kappa\in\{\mathrm{dir},\mathrm{reg},\mathrm{sym}\}$ and $S\subseteq_{\rm fin}\mathrm{Cmd}$. The
three combinators are exactly `_COMBINATOR_KINDS`
(`src/sandbox_verify/extractors/sbpl_parser.py:309`) and the multi-valued command filters are
exactly `_MULTI_SCALAR_KINDS` (`ibid.:311–318`); `SBPLFilter`
(`src/sandbox_verify/extractors/ast_types.py:58–99`) carries the `children` list that represents the
combinator tree and the `param_name` field that records an unexpanded `(param "NAME")`.

**Definition 3.1 (parameter closure).** $\llbracket x\rrbracket_\pi=x$ for $x\in X$ and
$\llbracket x\rrbracket_\pi=\pi(x)$ for $x\in\mathrm{PName}$, undefined when $x\notin\mathrm{dom}(\pi)$.
A filter with an undefined parameter is *unbound*; by the model's convention an unbound filter is
unsatisfiable, so an unbound $\mathsf{allow}$ rule grants nothing and an unbound $\mathsf{deny}$
rule denies nothing. Invariant N1 (`docs/audit-catalog.md` §4.2) requires every emitted parameter to
have a binding, making unboundedness a compiler rejection rather than a silent weakening; §7.4
proves this is necessary for soundness.

### 3.2 The operation-specificity lattice

Let $\mathrm{Op}$ be the set of operation tokens appearing in profiles. Order it by
*specificity*, writing $o\le t$ for "a clause mentioning $t$ applies to the concrete operation $o$":

$$
\begin{aligned}
&\textsf{file-write-unlink},\ \textsf{file-write-create},\ \textsf{file-write-data},\
\textsf{file-write-mode}\ \le\ \textsf{file-write*}\ \le\ \textsf{file*}\ \le\ \textsf{default},\\
&\textsf{file-read-data},\ \textsf{file-read-metadata}\ \le\ \textsf{file-read*}\ \le\ \textsf{file*}\ \le\ \textsf{default},\\
&\textsf{system-fcntl}\ \le\ \textsf{default}.
\end{aligned}
$$

**Proposition 3.2.** $(\mathrm{Op},\le)$ is a finite partial order with greatest element
$\textsf{default}$, in which every principal up-set ${\uparrow}o=\{t:o\le t\}$ is a chain. It is a
join-semilattice; it is not a meet-semilattice, since $\textsf{file-write-data}$ and
$\textsf{file-read-data}$ have two maximal lower bounds only if one adds a bottom.

*Proof.* Reflexivity and antisymmetry are immediate from the displayed Hasse diagram, which is a
forest of three branches rooted at $\textsf{file*}$ and $\textsf{system-fcntl}$ with
$\textsf{default}$ adjoined on top. In a forest-with-top, the up-set of any element is the unique
root path from that element, hence a chain, and joins exist because two elements' up-sets, being
chains in a tree with a common top, intersect in a nonempty chain whose minimum is the join.
$\square$

Chain-ness of ${\uparrow}o$ is used in §3.4: it means that for a fixed concrete operation the
tokens that can match it are *totally* ordered by specificity, so "the most specific matching
token" is well defined whenever a rule matches.

**Definition 3.3 (atom-to-token map).** The access atoms of Definition 2.8 map into $\mathrm{Op}$:

| Atom | Token $\mathrm{tok}(\alpha)$ | Where the atom arises |
| --- | --- | --- |
| $\textsf{rd-data}$ | $\textsf{file-read-data}$ | \textsc{ORd} |
| $\textsf{rd-meta}$ | $\textsf{file-read-metadata}$ | \textsc{ORd}, \textsc{Ln} |
| $\textsf{wr-data}$ | $\textsf{file-write-data}$ | \textsc{OWr} |
| $\textsf{wr-create}$ | $\textsf{file-write-create}$ | \textsc{Cr}, \textsc{Mk}, \textsc{Sy}, \textsc{Rn}, \textsc{Ln} |
| $\textsf{wr-unlink}$ | $\textsf{file-write-unlink}$ | \textsc{Un}, \textsc{Rn} |
| $\textsf{wr-mode}$ | $\textsf{file-write-mode}$ | metadata mutation (outside the nine) |
| $\textsf{fcntl}$ | $\textsf{system-fcntl}$ | \textsc{Fc} |

Every token in the table is attested in the pinned corpus: `file-read*` and `file-write*` in
`G3:85–113` and `src/sandbox_verify/extractors/gemini_cli.py:351–467`, `file-write-unlink` with
`(vnode-type DIRECTORY)` in `C5:728–732` and
`src/sandbox_verify/extractors/codex.py:264,519,528,600`, and `system-fcntl` with
`(fcntl-command 80 110)` in `C5:984–997` and
`src/sandbox_verify/extractors/codex.py:301,605`.

### 3.3 Filter satisfaction

Fix an atom $\alpha$ with context $\langle q,m,i,\kappa,\mathit{cmd}\rangle$, where $q$ is the
canonical path computed by $\mathrm{resolve}_\theta$, $i$ the object identity when the atom
concerns an existing object, $\kappa$ the vnode kind the atom concerns — $K(i)$ for an existing
object and the kind to be created for a $\textsf{wr-create}$ atom — and $\mathit{cmd}$ the command
identifier for $\textsf{fcntl}$.

$$
\begin{aligned}
\mathrm{Sat}_\pi(\mathrm{Literal}(x),\alpha) &\iff q=\llbracket x\rrbracket_\pi,\\
\mathrm{Sat}_\pi(\mathrm{Subpath}(x),\alpha) &\iff \llbracket x\rrbracket_\pi\preceq q,\\
\mathrm{Sat}_\pi(\mathrm{Regex}(\rho),\alpha) &\iff \mathrm{str}(q)\in\mathcal L(\rho),\\
\mathrm{Sat}_\pi(\mathrm{VnodeType}(\kappa_0),\alpha) &\iff \kappa=\kappa_0,\\
\mathrm{Sat}_\pi(\mathrm{FcntlCommand}(S),\alpha) &\iff \alpha\ \text{has kind}\ \textsf{fcntl}\
 \wedge\ \mathit{cmd}\in S,\\
\mathrm{Sat}_\pi(\mathrm{RequireAll}(\vec\phi),\alpha) &\iff \textstyle\bigwedge_j \mathrm{Sat}_\pi(\phi_j,\alpha),\\
\mathrm{Sat}_\pi(\mathrm{RequireAny}(\vec\phi),\alpha) &\iff \textstyle\bigvee_j \mathrm{Sat}_\pi(\phi_j,\alpha),\\
\mathrm{Sat}_\pi(\mathrm{RequireNot}(\phi),\alpha) &\iff \neg\,\mathrm{Sat}_\pi(\phi,\alpha),\\
\mathrm{Sat}_\pi(\mathrm{Param}(\mathit{name}),\alpha) &\iff q=\pi(\mathit{name}),
\end{aligned}
$$

and a rule's filter list is satisfied when every member is, i.e. the list is read as an implicit
$\mathrm{RequireAll}$ — the convention `renderRule` realizes by emitting a juxtaposed filter
sequence (`S2:638–650`). A rule with an *empty* filter list is satisfied by every atom; `renderRule`
suppresses empty filter sets, so the empty-filter case arises only from a deliberately unfiltered
clause such as `(allow file-read*)` (`src/sandbox_verify/extractors/codex.py:466`).

Two points matter for the theorems.

* $\mathrm{Sat}$ is evaluated against the **canonical** path $q$, not the requested spelling. With
  Proposition 2.6 this gives: *no SBPL path filter on an existing object can be evaded by case
  variation* $\mathbf{(A\text{-}canon)}$. The complementary Proposition 2.7 shows the one place
  where the requested spelling survives — a $\mathrm{Slot}$ — and §6 uses it for a $k=1$ class.
* $\mathrm{Regex}$ matching is on the *string rendering* $\mathrm{str}(q)$, which re-introduces
  separators. The anchoring discipline is a compiler choice:
  `globToRegex` anchors at both ends and `denyGlobRegex` inserts an optional descendant suffix
  before the end anchor (`S3:231–233,250–253`), while `seatbelt_regex_for_glob` makes single stars
  and `?` component-local and lets a doubled star consume separators (`C5:607–685`). A
  $\mathrm{Regex}$ filter is therefore *more* expressive than $\mathrm{Subpath}$ and *less*
  structurally constrained; invariant N2 (`docs/audit-catalog.md` §4.2) exists to keep the anchor
  separate from the pattern so that the two cannot be confused.
* The *surface* of $\rho$ is a raw literal, and the surface is not the pattern. A macOS SBPL regex
  literal `#"..."` unescapes only `\"`; every other backslash, single or doubled, reaches the POSIX
  regex compiler verbatim (`src/sandbox_verify/harden/sbpl_hardener.py:30–33`). Emitting $\rho$
  through a string-escaping layer therefore does not round-trip: the surface `#"\\.env"` denotes the
  language of `\\.env` — an escaped backslash, then any character, then `env` — whose every word
  begins with a backslash, whereas `#"\.env"` denotes $\{\mathtt{.env}\}$. The two languages are
  *disjoint*, so a doubly escaped deny clause is not a coarser or a finer deny but an unrelated one,
  inert at the target it names; and in general a double-escape repair is a move between incomparable
  languages, not a widening. §7.2's H-SBPL-6 repairs this in deny position, and Proposition 7.8
  records why the repair must be additive.

**Lemma 3.4 (subpath closure).** $\{\,q : \mathrm{Sat}_\pi(\mathrm{Subpath}(x),\alpha)\,\}
= L(\mathrm{Subpath}(\llbracket x\rrbracket_\pi))$ and
$\{\,q:\mathrm{Sat}_\pi(\mathrm{Literal}(x),\alpha)\,\}=L(\mathrm{Literal}(\llbracket x\rrbracket_\pi))$,
with $L$ the source-language denotation of base §2.1.

*Proof.* By definition, $\llbracket x\rrbracket_\pi\preceq q$ iff $q=\llbracket x\rrbracket_\pi z$
for some $z\in X$, which is base §2.1's $L(\mathrm{Subpath}(\cdot))$; the literal case is the
singleton. $\square$

Lemma 3.4 is the bridge between $\llbracket Q\rrbracket_{\rm SBPL}$ and the source regions
$R_P,W_P,D^r_P,D^w_P$: it lets a refinement proof compare a profile's filter languages with the
policy's selector languages in one and the same ambient set $X$. Base §2.1's warning applies
unchanged — "a literal field and a syntactically identical glob can denote different sets", which
in this model is the difference between $\mathrm{Literal}$ and a $\mathrm{Regex}$ carrying a
descendant suffix.

### 3.4 Evaluation: last match wins over covering tokens

**Definition 3.5 (match set).** For a prepared profile $Q_{\rm SBPL}$ and an atom $\alpha$,

$$
\mathrm{Match}(Q_{\rm SBPL},\alpha)=
\bigl\{\,j\in\{1,\ldots,n\}\ :\ \exists t\in\mathrm{ops}(r_j).\ \mathrm{tok}(\alpha)\le t
\ \wedge\ \mathrm{Sat}_\pi(\varphi_j,\alpha)\,\bigr\}.
$$

**Definition 3.6 (order convention).**

$$
\mathrm{eval}^{\rm ord}_{\rm SBPL}(Q,\alpha)=
\begin{cases}
 \mathrm{act}\bigl(r_{\max\mathrm{Match}(Q,\alpha)}\bigr) & \mathrm{Match}(Q,\alpha)\neq\varnothing,\\
 \delta_0 & \text{otherwise.}
\end{cases}
$$

**Definition 3.7 (specificity convention).** Let
$\mathrm{Spec}(Q,\alpha)=\min_{\le}\{\,t : \exists j\in\mathrm{Match}(Q,\alpha).\ t\in\mathrm{ops}(r_j)
\wedge \mathrm{tok}(\alpha)\le t\,\}$, well defined because ${\uparrow}\mathrm{tok}(\alpha)$ is a
chain (Proposition 3.2), and let $\mathrm{Match}^{\rm spec}$ restrict $\mathrm{Match}$ to rules
mentioning that minimal token. Then

$$
\mathrm{eval}^{\rm spec}_{\rm SBPL}(Q,\alpha)=
\begin{cases}
 \mathrm{act}\bigl(r_{\max\mathrm{Match}^{\rm spec}(Q,\alpha)}\bigr) & \mathrm{Match}(Q,\alpha)\neq\varnothing,\\
 \delta_0 & \text{otherwise.}
\end{cases}
$$

The model takes $\mathrm{dec}_{\rm SBPL}(Q,\alpha)=\mathrm{eval}^{\rm ord}_{\rm SBPL}(Q,\alpha)$ as
primary $\mathbf{(A\text{-}order)}$. The two conventions differ: under $\mathrm{eval}^{\rm ord}$ a
later broad clause overrides an earlier narrow one, under $\mathrm{eval}^{\rm spec}$ it does not.
`docs/audit-catalog.md` §3's evidence convention states that "profile assembly order alone does not
establish a kernel conflict-resolution rule", so the model must not depend on the choice. It does
not:

**Definition 3.8 (canonical deny-last stratification).** $Q$ is *canonically deny-last
stratified* when both hold:

1. **(S1) Stratification.** There is an index $\jmath$ with $\mathrm{act}(r_j)=\mathsf{allow}$ for
   $j\le\jmath$ and $\mathrm{act}(r_j)=\mathsf{deny}$ for $j>\jmath$.
2. **(S2) Per-stratum uniform specificity.** For every atom $\alpha$ and every
   $j\in\mathrm{Match}(Q,\alpha)$ with $j>\jmath$, some covering token of $r_j$ for $\alpha$ is
   $\le$-minimal in $\{\,t : \exists j'\in\mathrm{Match}(Q,\alpha).\ t\in\mathrm{ops}(r_{j'})
   \wedge\mathrm{tok}(\alpha)\le t\,\}$.

**Proposition 3.9 (convention independence).** If $Q$ is canonically deny-last stratified then for
every atom $\alpha$,

$$
\mathrm{eval}^{\rm ord}_{\rm SBPL}(Q,\alpha)=\mathsf{deny}
\iff \mathrm{eval}^{\rm spec}_{\rm SBPL}(Q,\alpha)=\mathsf{deny}
\iff \bigl(\mathrm{Match}(Q,\alpha)\cap(\jmath,n]\neq\varnothing\bigr)\ \vee\
 \bigl(\mathrm{Match}(Q,\alpha)=\varnothing\wedge\delta_0=\mathsf{deny}\bigr).
$$

*Proof.* If $\mathrm{Match}=\varnothing$ both conventions return $\delta_0$ and all three sides
agree. So let $J=\mathrm{Match}(Q,\alpha)\neq\varnothing$, let
$t_0=\mathrm{Spec}(Q,\alpha)$ be the $\le$-minimal covering token over $J$ — well defined because
${\uparrow}\mathrm{tok}(\alpha)$ is a chain (Proposition 3.2) — and let
$J^{\rm spec}=\mathrm{Match}^{\rm spec}(Q,\alpha)$, the members of $J$ mentioning $t_0$.

($\Leftarrow$ for both conventions.) Assume $J\cap(\jmath,n]\neq\varnothing$ and pick
$j_1=\max\bigl(J\cap(\jmath,n]\bigr)$. By (S1), $\mathrm{act}(r_{j})=\mathsf{deny}$ for all
$j>\jmath$ and $\mathrm{act}(r_j)=\mathsf{allow}$ for $j\le\jmath$, so $\max J=j_1$ and
$\mathrm{eval}^{\rm ord}$ returns $\mathsf{deny}$. By (S2), $r_{j_1}$ has a covering token that is
$\le$-minimal over $J$; minimality in a chain is uniqueness, so that token is $t_0$ and
$j_1\in J^{\rm spec}$. Since $J^{\rm spec}\subseteq J$ and $j_1=\max J$, also
$j_1=\max J^{\rm spec}>\jmath$, so $\mathrm{eval}^{\rm spec}$ returns $\mathsf{deny}$.

($\Rightarrow$ for both conventions.) If $J\cap(\jmath,n]=\varnothing$ then $J\subseteq[1,\jmath]$
and $J^{\rm spec}\subseteq[1,\jmath]$, so both maxima index $\mathsf{allow}$ rules by (S1) and both
conventions return $\mathsf{allow}$. $\square$

**Remark 3.10 (S2 is not redundant).** Stratification alone does not give Proposition 3.9. Take
$\alpha$ with $\mathrm{tok}(\alpha)=\textsf{file-write-data}$ and the two-rule profile
$r_1=(\mathsf{allow},\{\textsf{file-write-data}\},[\mathrm{Subpath}(x)],-)$,
$r_2=(\mathsf{deny},\{\textsf{file-write*}\},[\mathrm{Subpath}(x)],-)$ with $x\preceq q$. Then
$J=\{1,2\}$, $\jmath=1$, $t_0=\textsf{file-write-data}$ and $J^{\rm spec}=\{1\}$, so
$\mathrm{eval}^{\rm ord}=\mathsf{deny}$ while $\mathrm{eval}^{\rm spec}=\mathsf{allow}$. (S2) fails
here because the sole deny rule mentions the non-minimal token $\textsf{file-write*}$. The repair is
to emit the deny stratum at the same specificity as the finest matching allow clause — which is why
§7.1 states the hardening invariant as *canonical* deny-last stratification rather than mere
deny-last ordering.

Condition (S2) is what invariant N5 asks a defensive compiler to establish
(`docs/audit-catalog.md` §4.2: "resolve conflicting policy intents under an explicit source-language
priority relation … require a documented justification for any reordering"). Proposition 3.9 makes
every soundness result of §7 independent of $\mathbf{(A\text{-}order)}$. The completeness result of
§6 is stated under $\mathbf{(A\text{-}order)}$ alone, which is the weaker-defence reading and so the
right one for a witness-existence theorem; §8 records the asymmetry.

The ordering hypothesis is attested as an *obligation*, not as upstream behaviour: `generateSandboxProfile`
appends read rules, then write rules, then any `generateReadDenyUnlinkRules` output, then optional
terminal rules (`S2:1077–1095,1114–1126,1406–1447`), and `buildSeatbeltProfile` concatenates base,
workspace, secret-pattern and forbidden-path fragments before an optional network fragment
(`G3:85–113,262–274`). Both are statements about the order of text construction only.

### 3.5 Unlink and rename guarding

**Definition 3.11 (unlink guard).** $Q$ *unlink-guards* a canonical path $x$ for kind $\kappa$ when
$\mathrm{dec}_{\rm SBPL}(Q,(\textsf{wr-unlink},\langle x,\cdot,\cdot,\kappa,\cdot\rangle))=\mathsf{deny}$.

**Lemma 3.12 (rename needs the source unlink right).** If $Q$ unlink-guards $q_1$ for kind
$K(i_1)$ then no $\mathtt{rename}(p,\tilde q)$ with
$\mathrm{can}(\mathrm{resolve}_\theta(F,p,\mathrm{false}))=q_1$ can take rule \textsc{Rn}.

*Proof.* Table 2.A puts $(\textsf{wr-unlink},\langle q_1,\ldots,K(i_1),\ldots\rangle)$ in
$\mathrm{Req}$, so \textsc{Auth} fails and \textsc{Deny} applies. $\square$

**Definition 3.13 (ancestor-complete pinning).** $Q$ is *ancestor-complete* for a set
$\mathcal O\subseteq X$ of protected canonical paths when for every $o\in\mathcal O$ and every
$x\in\mathrm{Front}(F,o)$ with $x\neq o$, $Q$ unlink-guards $x$ for kind $\mathrm{dir}$, and
additionally unlink-guards $o$ itself for kind $K(i_o)$.

**Theorem 3.14 (relocation immobility).** Let $Q$ be ancestor-complete for $\mathcal O$ at state
$s=(F,\eta)$, and let $o\in\mathcal O$ with
$\mathrm{resolve}_\theta(F,o,\mathrm{false})=\mathrm{Found}(i_o,o,m)$. Then for every request $a$
and every successor $s\xrightarrow{a/o'}s'=(F',\eta')$ with $o'=\mathrm{ok}(e)$, the entries of $F'$
along $\mathrm{Front}(F,o)$ agree with those of $F$, and hence
$\mathrm{resolve}_\theta(F',o,\mathrm{false})=\mathrm{Found}(i_o,o,m)$.

*Proof.* Case analysis over the nine operations, using Lemma 2.4 to reduce the claim to "no entry
on $\mathrm{Front}(F,o)$ changes".

* $\mathtt{open\_read}$, $\mathtt{fcntl\_op}$: $F'=F$ by \textsc{ORd}, \textsc{Fc}.
* $\mathtt{open\_write}$: changes $B$ only; $E$ is untouched.
* $\mathtt{create\_file}$, $\mathtt{mkdir}$, $\mathtt{symlink}$: \textsc{Cr}, \textsc{Mk},
  \textsc{Sy} require $\mathrm{resolve}_\theta(F,p,\mathrm{false})=\mathrm{Slot}(d,n,q,m)$, i.e.
  $E(d,n)$ undefined in $F$. Every entry on $\mathrm{Front}(F,o)$ is *defined* in $F$ (it is on the
  resolution path of an existing object), so $(d,n)$ is not one of them; the update
  $E[(d,n)\mapsto i]$ leaves them fixed.
* $\mathtt{unlink}$: \textsc{Un} requires $\textsf{wr-unlink}@q$ to be allowed. If
  $q\in\mathrm{Front}(F,o)$ then ancestor-completeness denies that atom, so \textsc{Deny} fires and
  $F'=F$; the hypothesis $o'=\mathrm{ok}(e)$ excludes this branch. Hence
  $q\notin\mathrm{Front}(F,o)$ and the removed entry is off the frontier.
* $\mathtt{rename}$: \textsc{Rn} requires $\textsf{wr-unlink}@q_1$ and $\textsf{wr-create}@q_2$.
  By the same argument $q_1\notin\mathrm{Front}(F,o)$. The added entry sits at $q_2$; if
  $q_2\in\mathrm{Front}(F,o)$ then $q_2$ is a *defined* entry in $F$, so $\mathrm{res}_2$ is
  $\mathrm{Found}$, and \textsc{Rn} then additionally requires $\textsf{wr-unlink}@q_2$, which
  ancestor-completeness denies. Hence $q_2\notin\mathrm{Front}(F,o)$ as well.
* $\mathtt{link}$: \textsc{Ln} requires a $\mathrm{Slot}$ at the destination, so as in the creation
  cases the written entry is undefined in $F$ and off the frontier.

In every surviving branch $E'$ agrees with $E$ on $\mathrm{Front}(F,o)$, and $K,S$ on the objects
bound there are untouched (no rule changes $K$ or $S$ of an existing object). Lemma 2.4 then gives
the stated resolution equality. $\square$

Theorem 3.14 is the formal content of `generateReadDenyUnlinkRules` and `moveBlockingFilters`
(`S2:841–860,1406–1447`), whose recorded contribution is "pins glob baseDir and ancestors; omits
intermediate `**`-matched directories"
(`src/sandbox_verify/extractors/sandbox_runtime.py:228–236`), and of the ancestor-deny emission at
`src/sandbox_verify/extractors/codex.py:264`. Its hypothesis is *completeness* of the pinning. The
clause "omits intermediate `**`-matched directories" names exactly the hypothesis failure that
§6.5 turns into a $k=2$ witness class and §7.2 turns into a proof obligation.

**Corollary 3.15 (frontier chain economy).** Ancestor-completeness for $o$ requires $|o|$ guards,
and no fewer: $\mathrm{Front}(F,o)$ is a chain of that length and relocating *any* of its members
changes $o$'s canonical path. Conversely, a single relocation of the $\preceq$-least unguarded
member of $\mathrm{Front}(F,o)$ removes every deeper member from $o$'s path at once.

*Proof.* The first claim is Theorem 3.14 applied to a $Q$ missing one guard, with the relocation of
that member as witness. For the second, let $x$ be the least unguarded frontier member and
$\mathtt{rename}(x,z)$ succeed with $z\not\succeq x$. By \textsc{Rn} the entry binding of $x$ moves
to $z$, so $o$'s resolution now accumulates $z$ followed by the residual $o\setminus x$, and no
proper prefix of the new canonical path extends $x$. $\square$

Corollary 3.15's second half is the *absorption* fact that caps the de-guard role at one step in
Lemma E2 (§6.5): guards along a path form a chain, and one relocation clears the whole chain.

### 3.6 Descriptor operations

$\mathtt{fcntl\_op}$ is guarded by $\mathrm{FcntlCommand}$ filters alone, since \textsc{Fc} draws
its atom's context from the handle table and leaves $F$ fixed. The pinned corpus emits
`(deny system-fcntl (fcntl-command 80 110))` (`C5:984–997`, reproduced at
`src/sandbox_verify/extractors/codex.py:301,605`), and the extractor's
`ParsedSBPLProfile.has_fcntl_deny` checks that a profile denies `system-fcntl` for *every*
identifier in a requested set (`src/sandbox_verify/extractors/ast_types.py:216–232`).

**Definition 3.16 (command coverage).** $Q$ *covers* a required command set
$S^\star\subseteq\mathrm{Cmd}$ when for every $\mathit{cmd}\in S^\star$ and every context,
$\mathrm{dec}_{\rm SBPL}(Q,(\textsf{fcntl},\langle\cdot,\cdot,\cdot,\cdot,\mathit{cmd}\rangle))=\mathsf{deny}$.

**Lemma 3.17.** If $Q$ is deny-last stratified with a terminal rule
$(\mathsf{deny},\{\textsf{system-fcntl}\},[\mathrm{FcntlCommand}(S)],-)$ and $S^\star\subseteq S$,
then $Q$ covers $S^\star$.

*Proof.* For $\mathit{cmd}\in S^\star\subseteq S$ the terminal rule is in $\mathrm{Match}$ and is
the maximum index, so $\mathrm{eval}^{\rm ord}$ returns its action $\mathsf{deny}$. Under
$\mathrm{eval}^{\rm spec}$, $\textsf{system-fcntl}$ is $\le$-minimal in its own up-set
$\{\textsf{system-fcntl},\textsf{default}\}$, so the uniform-specificity side condition of
Proposition 3.9 holds automatically for `system-fcntl` clauses and the same conclusion follows.
$\square$

The model deliberately assigns $\mathrm{Cmd}$ no interpretation. The two identifiers $80$ and $110$
appear as literal constants in the pinned source; invariant N7 requires platform command numbers to
be translated through a versioned table $\mathrm{tbl}_\theta$, and the model's obligation is that
$S^\star$ be *covered*, not that any particular numeral be given a name. Attributing a semantics to
a numeral would be exactly the kind of undocumented-kernel-semantics assumption the evidence
convention forbids.

---

## 4. Operational semantics of bubblewrap mount namespaces: $\llbracket Q\rrbracket_{\rm bwrap}$

### 4.1 Mount plans

A prepared bwrap program is an **ordered mount plan** together with a resource ledger:

$$
Q_{\rm bwrap}=\bigl(\ [m_1,\ldots,m_n],\ \Pi,\ \mathrm{Syn}\ \bigr),
$$

where each $m_\iota$ is a mount action, $\Pi$ is the set of retained open source handles and
$\mathrm{Syn}$ the set of synthetic placeholder targets. The triple mirrors `BwrapArgs` with the
retained files returned by `render_argv` (`C1:147–154`, `C2:67–73,138–147`), the pin map
`MountSources::pin` (`C1:1292–1318`) and `SyntheticMountTarget` (`C1:189–216,204–216`).
`docs/audit-catalog.md` §1 insists on preserving the output's type: "comparing command strings alone
would discard the retained files returned by `BwrapArgs::render_argv`". The model honours that by
making $\Pi$ and $\mathrm{Syn}$ first-class components of $Q_{\rm bwrap}$ rather than side effects.

**Definition 4.1 (mount actions).** A mount action is one of

$$
\begin{aligned}
m ::=\ & \mathsf{roBind}(\mathit{src},\mathit{dst})
 \mid \mathsf{bind}(\mathit{src},\mathit{dst})
 \mid \mathsf{devBind}(\mathit{src},\mathit{dst})\\
 &\mid \mathsf{roBindTry}(\mathit{src},\mathit{dst})
 \mid \mathsf{bindTry}(\mathit{src},\mathit{dst})
 \mid \mathsf{tmpfs}(\mathit{dst})
 \mid \mathsf{remountRo}(\mathit{dst})\\
 &\mid \mathsf{symlink}(\mathit{text},\mathit{dst})
 \mid \mathsf{dev}(\mathit{dst})
 \mid \mathsf{dir}(\mathit{dst}).
\end{aligned}
$$

The ten constructors are exactly the subset of `TWO_ARG_MOUNT_OPS` and `ONE_ARG_MOUNT_OPS`
(`src/sandbox_verify/extractors/bwrap_parser.py:32–66`) that carry filesystem-authorization content,
and $\{\mathsf{roBind},\mathsf{roBindTry},\mathsf{remountRo}\}$ are the members of
`READONLY_BWRAP_OPS` (`src/sandbox_verify/extractors/ast_types.py:236–245`) among them. `Op`
distinguishes bind, data, mask, directory and remount operations (`C2:17–46`); `BwrapMountOp`
retains `op`, `dest`, `src`, `perms`, `size` and `order`
(`src/sandbox_verify/extractors/ast_types.py:247–286`), and the `order` field is what makes the
sequence, rather than the set, the semantic object.

### 4.2 Setup transition

A **mount table** is a finite sequence $M=\langle \mu_1,\ldots,\mu_N\rangle$ of records

$$
\mu=\bigl(\ \mathrm{dst}\in X,\ \ \mathrm{root}\in I\cup\{\star\},\ \
\mathrm{rw}\in\{\mathsf{ro},\mathsf{rw}\},\ \ \mathrm{kind},\ \ \mathrm{own}\in\mathbb B,\ \
\mathrm{idx}\in\mathbb N\ \bigr),
$$

with $\mathrm{dst}$ the attachment location, $\mathrm{root}$ the host object the mount exposes
($\star$ for a fresh in-memory filesystem), $\mathrm{rw}$ the mutability, $\mathrm{kind}$ one of
$\{\mathsf{bindK},\mathsf{tmpfsK},\mathsf{devK},\mathsf{dirK},\mathsf{symK}\}$, $\mathrm{own}$ the
ownership flag required by invariant N6, and $\mathrm{idx}$ the stacking index. This record is the
semantic reading of base §3.1's "$M$ records the namespace views, their mount identities, roots and
attachment locations".

**Definition 4.2 (setup).** $\mathrm{eval\_setup}(M_0,[m_1,\ldots,m_n])=M_n$ where
$M_\iota=\mathrm{step}(M_{\iota-1},F_0,m_\iota)$ and $\mathrm{step}$ appends one record, or fails,
according to:

| Action | New record appended to $M_{\iota-1}$ | Failure condition |
| --- | --- | --- |
| $\mathsf{roBind}(\mathit{src},\mathit{dst})$ | $(\mathit{dst},\ \mathrm{obj}(\mathit{src}),\ \mathsf{ro},\ \mathsf{bindK},\ \mathrm{false},\ \iota)$ | $\mathit{src}$ unresolvable, or $\mathit{dst}$ not absolute |
| $\mathsf{bind}(\mathit{src},\mathit{dst})$ | $(\mathit{dst},\ \mathrm{obj}(\mathit{src}),\ \mathsf{rw},\ \mathsf{bindK},\ \mathrm{false},\ \iota)$ | as above |
| $\mathsf{devBind}(\mathit{src},\mathit{dst})$ | $(\mathit{dst},\ \mathrm{obj}(\mathit{src}),\ \mathsf{rw},\ \mathsf{devK},\ \mathrm{false},\ \iota)$ | as above |
| $\mathsf{roBindTry}/\mathsf{bindTry}$ | as $\mathsf{roBind}/\mathsf{bind}$ | **never**: an unresolvable $\mathit{src}$ yields $M_\iota=M_{\iota-1}$ |
| $\mathsf{tmpfs}(\mathit{dst})$ | $(\mathit{dst},\ \star,\ \mathsf{rw},\ \mathsf{tmpfsK},\ \mathrm{true},\ \iota)$ | $\mathit{dst}$ not absolute |
| $\mathsf{remountRo}(\mathit{dst})$ | $(\mathit{dst},\ \mathrm{root}(\mathrm{mount\_of}(M_{\iota-1},\mathit{dst})),\ \mathsf{ro},\ \mathrm{kind}(\cdot),\ \mathrm{own}(\cdot),\ \iota)$ | no mount covers $\mathit{dst}$ |
| $\mathsf{symlink}(\mathit{text},\mathit{dst})$ | $(\mathit{dst},\ \star,\ \mathsf{ro},\ \mathsf{symK},\ \mathrm{true},\ \iota)$ with $S(\cdot)=\mathit{text}$ | $\mathit{dst}$ occupied |
| $\mathsf{dev}(\mathit{dst})$ | $(\mathit{dst},\ \star,\ \mathsf{rw},\ \mathsf{devK},\ \mathrm{true},\ \iota)$ | $\mathit{dst}$ not absolute |
| $\mathsf{dir}(\mathit{dst})$ | $(\mathit{dst},\ \star,\ \mathsf{rw},\ \mathsf{dirK},\ \mathrm{true},\ \iota)$ | $\mathit{dst}$ not absolute |

Here $\mathrm{obj}(\mathit{src})=\mathrm{obj}(\mathrm{resolve}_\theta(F_0,\mathit{src},\mathrm{true}))$
*pinned at setup time*. The pinning is semantically load-bearing and is not a detail:

**Definition 4.3 (pinned sources).** $\Pi=\{\,(\mathit{src},\ \mathrm{obj}(\mathit{src}))\,\}$ for
every non-try bind action, built by canonicalizing and opening each new entry in a map indexed by
the requested root (`MountSources::pin`, `C1:1292–1318`), with the recorded identity being device
and inode (`FileIdentity::from_metadata`, `C1:189–216`).

**Lemma 4.4 (pin stability).** For a mount record $\mu$ with $\mathrm{root}(\mu)=i$ obtained from
$\Pi$, no request of §2.4 changes $\mathrm{root}(\mu)$. Consequently the *object* a mount exposes is
fixed for the run, even if the host path $\mathit{src}$ is later rebound to a different object.

*Proof.* $\mathrm{root}(\mu)$ is an element of $I$, and $I$ is only extended, never retargeted, by
the nine rules: \textsc{Cr}, \textsc{Mk}, \textsc{Sy} allocate fresh identities; \textsc{Un},
\textsc{Rn}, \textsc{Ln} change $E$ only; \textsc{OWr} changes $B$ only. Hence $i$ remains the same
object. The host path may be rebound — $E$ may change along $\mathit{src}$ — but $\mu$ does not
consult $\mathit{src}$ after setup. $\square$

Lemma 4.4 is the formal content of "preserve the output's type" and of invariant N6's requirement
to "make … source identity … explicit" and "require immutable backing for a read-only substitute"
(`docs/audit-catalog.md` §4.2). It is also the reason a bind-mount plan is *not* vulnerable to
post-setup replacement of its source path, whereas a plan that re-resolved paths at access time
would be.

### 4.3 Mount lookup

$\mathbf{(A\text{-}occlude)}$ A mount record attached at $x$ with stacking index $s$ **occludes**
every record attached at $y\succeq x$ with index $<s$: mounting over a location hides the subtree
beneath it, nested mounts included.

**Definition 4.5 (live records and lookup).** Put

$$
\mathrm{live}(M)=\bigl\{\,\mu\in M\ :\ \neg\exists\,\nu\in M.\ \mathrm{dst}(\nu)\preceq\mathrm{dst}(\mu)
\ \wedge\ \mathrm{idx}(\nu)>\mathrm{idx}(\mu)\,\bigr\},
$$

$$
\mathrm{mount\_of}(M,p)=
\max_{\,\bigl(|\mathrm{dst}(\mu)|,\ \mathrm{idx}(\mu)\bigr)}
\bigl\{\,\mu\in\mathrm{live}(M)\ :\ \mathrm{dst}(\mu)\preceq p\,\bigr\},
$$

the maximum taken in the lexicographic order on $(\text{depth},\text{stacking index})$ — **longest
prefix first, latest stacked mount as tie-break** — and undefined when the set is empty.

**Definition 4.6 (effective mutability and translation).** For $p\in X$ with
$\mu=\mathrm{mount\_of}(M,p)$ and $\mathrm{dst}(\mu)\,z=p$,

$$
\mathrm{rw}(M,p)=\mathrm{rw}(\mu),\qquad
\mathrm{xlate}(M,p)=\bigl(\mathrm{root}(\mu),\ z\bigr),\qquad
\mathrm{vis}(M,p)\iff \mathrm{mount\_of}(M,p)\ \text{is defined}.
$$

The resolver's mount-crossing operator of §2.2 is then
$\mathrm{mt}(F,q,d)=\bigl(d',\ \mathrm{idm}(\mu)\bigr)$ where $\mu=\mathrm{mount\_of}(M,q)$ and
$d'=\mathrm{root}(\mu)$ if $\mathrm{dst}(\mu)=q$, and $d'=d$ otherwise. Checking at every component
boundary realizes longest-prefix lookup, because the deepest attachment location that is a prefix of
$p$ is the last one encountered.

**Proposition 4.7 (sorted plans are occlusion-free).** If the plan satisfies
$|\mathrm{dst}(m_1)|\le\cdots\le|\mathrm{dst}(m_n)|$ then $\mathrm{live}(M_n)=M_n$ and
$\mathrm{mount\_of}$ reduces to plain longest-prefix lookup with latest-index tie-break.

*Proof.* Suppose $\mu=M_n[\iota]$ were occluded by $\nu=M_n[\jmath]$, so
$\mathrm{dst}(\nu)\preceq\mathrm{dst}(\mu)$ and $\jmath>\iota$. A component prefix is no longer than
its extension, so $|\mathrm{dst}(\nu)|\le|\mathrm{dst}(\mu)|$. The sort gives
$|\mathrm{dst}(\mu)|\le|\mathrm{dst}(\nu)|$ since $\iota<\jmath$. Hence
$|\mathrm{dst}(\nu)|=|\mathrm{dst}(\mu)|$, and a prefix of equal length is equal, so
$\mathrm{dst}(\nu)=\mathrm{dst}(\mu)$ — a *replacement* at the same location, which the definition of
$\mathrm{live}$ counts as occlusion of the earlier record but does not hide any third record.
Therefore no record with a strictly deeper destination is occluded, and every surviving record is
reachable by longest-prefix lookup. $\square$

`buildBwrapArgs` orders its collected mounts by increasing `dest.length` (`G1:33–43,244–258`), so
Proposition 4.7 applies to the collected portion of that plan; the catalog notes that "the sort
applies to the collected array only", so the initial words — session and namespace options, the
read-only root, device and process filesystems and a `/tmp` temporary filesystem (`G1:33–82`) —
are outside its scope and must be checked separately. `render_argv` instead traverses the vector in
the order given (`C2:67–81,135–147`), so for that renderer occlusion-freedom is a *proof obligation
on the planner*, discharged by invariant N5's ordering constraints
(`docs/audit-catalog.md` §4.2). This is a representation-level statement; whether a kernel implements
$\mathbf{(A\text{-}occlude)}$ remains `NEEDS-LINUX-ORACLE`.

**Lemma 4.8 (mount monotonicity of writes).** If $\mathrm{rw}(M,q)=\mathsf{ro}$ then no successful
step of §2.4 has $q\in W_e$.

*Proof.* Every rule producing a nonempty $W_e$ — \textsc{OWr}, \textsc{Cr}, \textsc{Mk},
\textsc{Un}, \textsc{Rn}, \textsc{Sy}, \textsc{Ln} — carries the premise
$\mathrm{rw}(M,\cdot)=\mathsf{rw}$ at each of its written canonical paths; for \textsc{OWr} the
alternative \textsc{OWr-Ro} fires instead. $\square$

Lemma 4.8 is why read-only mount masking is a sound realization of a write denial, and it is the
only place where bwrap enforces a write restriction: unlike SBPL and Landlock, the bwrap backend has
no per-operation predicate, so $\mathrm{dec}_{\rm bwrap}$ is determined entirely by the table.

**Definition 4.9 (bwrap decisions).**

$$
\mathrm{dec}_{\rm bwrap}(Q_{\rm bwrap},\alpha)=
\begin{cases}
 \mathsf{deny} & \neg\,\mathrm{vis}(M,q_\alpha),\\
 \mathsf{deny} & \alpha\ \text{is a write atom}\ \wedge\ \mathrm{rw}(M,q_\alpha)=\mathsf{ro},\\
 \mathsf{allow} & \text{otherwise.}
\end{cases}
$$

In particular $\mathrm{dec}_{\rm bwrap}$ ignores $\textsf{fcntl}$ entirely: descriptor operations are
not expressible in a mount plan. The corresponding mechanism in the pinned corpus is a separate
seccomp program (`G2:50–70,78–98`; `C3:247–250,434–441`), and `docs/audit-catalog.md` §3 states that
"a process rule, an I/O control and a seccomp program are separate observations". Invariant N7
therefore records a *mandatory-layer* obligation for this backend rather than a mount action, and
§7.5 proves soundness only relative to that separate layer being installed.

### 4.4 Cross-mount rename

**Proposition 4.10 (mount EXDEV strictly refines volume EXDEV).** Let
$q_1,q_2$ be the canonical source and destination paths of a $\mathtt{rename}$. Then
$\textsc{SameMount}\Rightarrow\textsc{SameVol}$ is *not* valid in general, and
$\textsc{SameVol}\Rightarrow\textsc{SameMount}$ is *not* valid either; the conjunction of both
premises in rule \textsc{Rn} is therefore not redundant.

*Proof.* For the first non-implication, take a single bind mount whose root is a directory
containing two subtrees on different volumes — possible because $V$ is assigned per object, and a
bind mount exposes an object, not a volume. Then $\mathrm{mount\_of}$ agrees while $V$ differs. For
the second, take two bind mounts $\mu_1,\mu_2$ at distinct destinations whose roots lie on the same
volume; then $V$ agrees while $\mathrm{mount\_of}$ differs. $\square$

Proposition 4.10 is a precise form of the catalog's remark that the mount vocabulary of `C2:17–46`
"does not establish the outcome of such an operation": the model records two independent reasons for
`EXDEV` and does not conflate them. For the SBPL and Landlock backends $M$ is a single ambient view,
so \textsc{SameMount} degenerates to $\mathrm{true}$ and only \textsc{SameVol} constrains
relocation.

**Corollary 4.11.** In a mount plan whose destinations form an antichain of distinct roots, every
cross-destination $\mathtt{rename}$ fails with $\textsc{exdev}$, so Theorem 3.14's immobility
conclusion holds *without* any unlink guard. In a plan with a single root bind covering the whole
workspace, no such protection exists and relocation is constrained only by
$\mathrm{rw}$ and $V$.

### 4.5 Setup-time compilation boundaries

Four boundaries of the setup phase are stated here because each is the hypothesis of a lemma in §6
and a proof obligation in §7. Each is a property of a *plan*, not a claim about any upstream
compiler.

**(B1) Finite directory-scan depth cutoff.** Let $\delta\in\mathbb N\cup\{\infty\}$ be the scan
budget and, for a selector $e$ with base directory $\mathrm{base}(e)$ — the longest metacharacter-free
prefix — define the *enumerated* set

$$
\mathrm{Enum}_\delta(F_0,e)=
\bigl\{\,q\in L(e)\ :\ |q|\le|\mathrm{base}(e)|+\delta\ \wedge\
\mathrm{resolve}_\theta(F_0,q,\mathrm{false})=\mathrm{Found}(\cdot)\,\bigr\}.
$$

By base §5.1, $d(e)=\infty$ for a $\mathrm{Subpath}$ or a glob with a recursive segment, so
$\mathrm{Enum}_\delta(F_0,e)\subsetneq L(e)\cap\mathrm{dom}(F_0)$ whenever $F_0$ contains a match
deeper than $|\mathrm{base}(e)|+\delta$. The budget is a real compiler input: a mandatory-deny search
depth of $3$ (`src/sandbox_verify/extractors/sandbox_runtime.py:106`,
`S1:441–456,542–558`), the `GlobWalk` traversal state (`S6:1308–1337`), and
`effective_glob_scan_depth` with `merge_glob_scan_max_depth`, which represents three cases through
`Option<GlobScanDepth>`, lets only a deny glob contribute a bound, gives unbounded scans priority and
takes the maximum of two finite bounds (`C7:222–262`).

Invariant N3 states the acceptance condition: "for a required rule, accept an incomplete enumeration
only if a symbolic representation independently establishes the requested scope. Otherwise reject."
In this model a symbolic representation is a mount or filter whose *language* is $L(e)$ rather than
$\mathrm{Enum}_\delta(F_0,e)$ — for instance a $\mathrm{Subpath}$ filter in SBPL, or a single
$\mathsf{roBind}$ at $\mathrm{base}(e)$ when $L(e)={\downarrow}\mathrm{base}(e)$.

**(B2) File-only enumeration.** A plan enumerates *file-only* when

$$
\mathrm{Enum}^{\rm file}_\delta(F_0,e)=
\bigl\{\,q\in\mathrm{Enum}_\delta(F_0,e)\ :\ K(\mathrm{obj}(q))=\mathrm{reg}\,\bigr\},
$$

omitting directories, and in particular omitting *empty* directories that belong to $L(e)$. Write
$\mathrm{Mask}(Q)=\{\mathrm{dst}(\mu):\mathrm{rw}(\mu)=\mathsf{ro}\}$ for the masked destinations.
If $x\in L(e)\cap\mathrm{dom}(F_0)$ is an empty directory and
$x\notin\mathrm{Mask}(Q)$ with no masked proper prefix, then for every name $n$,
$\mathrm{rw}(M,xn)=\mathsf{rw}$, so by Table 2.A a single $\mathtt{create\_file}(xn)$ is authorized.
The enumeration boundary is therefore *not* conservative: it is exactly a creation gap at a depth
the scan did visit.

**(B3) Allowed-path parent widening versus exact-scope preservation.** Suppose
$\mathrm{resolve}_\theta(F_0,p,\mathrm{false})=\mathrm{Slot}(d,n,q,m)$ for a policy-allowed future
output name $q$. Two plans are possible.

* *Exact scope.* Emit $\mathsf{dir}(q)$ or a synthetic target at $q$ alone. The authorized write set
  contributed is $\{q\}\cup{\downarrow}q$, matching the intent.
* *Parent widening.* Emit $\mathsf{bind}(\mathrm{can}(d),\mathrm{can}(d))$. The authorized write set
  contributed is ${\downarrow}\mathrm{can}(d)\supseteq\{q\}$, and the inclusion is strict whenever $d$
  has, or can acquire, any other entry.

Invariant N4's clause "never infer a parent-wide grant from a missing leaf" is precisely the
prohibition of the second option, and `docs/audit-catalog.md` §4.3 spells out the intended acceptance
decision: "a backend offering only a grant for the entire directory returns a scope diagnostic.
Granting the directory would change the set of authorized names." The formal statement:

**Lemma 4.12 (widening is unsound for $W_P$).** If $q\in L(A_W)$ but
${\downarrow}\mathrm{can}(d)\cap D^w_P\neq\varnothing$, then a parent-widened plan admits a one-step
run violating P1, namely $\mathtt{create\_file}(y)$ for any
$y\in{\downarrow}\mathrm{can}(d)\cap D^w_P$ resolving to a $\mathrm{Slot}$.

*Proof.* By Definition 4.9 the atom $(\textsf{wr-create},\langle y,\ldots\rangle)$ is allowed, since
$\mathrm{mount\_of}(M,y)$ is the widened writable bind. Rule \textsc{Cr} applies and records
$W_e=\{y\}$ with $y\in D^w_P$, contradicting P1's conjunct $W_e\cap D^w_P=\varnothing$. $\square$

**(B4) Denied-path omission versus placeholder mounting.** Suppose
$\mathrm{resolve}_\theta(F_0,p,\mathrm{false})=\mathrm{Slot}(d,n,q,m)$ for $q\in D^w_P$ — a protected
name that does not yet exist. Again two plans.

* *Omission.* No action at $q$. Then $\mathrm{rw}(M,q)$ inherits from the nearest covering mount; if
  that is writable, a single $\mathtt{create\_file}(q)$ violates P1 and, at termination, P3.
* *Placeholder mounting.* Install a `SyntheticMountTarget` of empty-file or empty-directory kind at
  $q$ (`C1:189–216,204–216`), with $\mathrm{own}=\mathrm{true}$ and $\mathrm{rw}=\mathsf{ro}$. Then
  $q$ is occupied, so \textsc{Cr-Exist} blocks creation, and $\mathrm{rw}(M,q)=\mathsf{ro}$ blocks
  writing by Lemma 4.8.

**Lemma 4.13 (placeholder soundness).** If for every $q\in D^w_P$ with a $\mathrm{Slot}$ resolution
the plan installs a read-only placeholder at $q$, and for every $q\in D^w_P$ with a $\mathrm{Found}$
resolution the plan installs $\mathsf{roBind}$ or $\mathsf{remountRo}$ covering $q$, then no run of
any length has $q\in W_e$ for $q\in D^w_P$.

*Proof.* For a $\mathrm{Found}$ target, Lemma 4.8 applies directly. For a $\mathrm{Slot}$ target,
the placeholder makes $\mathrm{resolve}_\theta$ return $\mathrm{Found}$ at $q$, so \textsc{Cr},
\textsc{Mk} and \textsc{Sy} are excluded by \textsc{Cr-Exist} and \textsc{Ln} by its $\mathrm{Slot}$
premise; \textsc{OWr} and \textsc{Un} and \textsc{Rn} are excluded by Lemma 4.8 since
$\mathrm{rw}(M,q)=\mathsf{ro}$. The claim holds at every length because neither $\mathrm{Mask}(Q)$
nor $\mathrm{live}(M)$ is changed by any request rule: $M$ is written only by
$\mathrm{eval\_setup}$. $\square$

Lemma 4.13 is the first *unbounded* soundness statement in this document — note its conclusion
quantifies over runs of any length, not over $\mathrm{Runs}^{\le k}$ for a fixed $k$ — and it is the
template for the invariant arguments of §7. The reason it is unbounded is structural: the bwrap
authorization state is entirely determined by $M$, and $M$ is immutable after setup. Both SBPL
(whose $Q$ is immutable) and Landlock (whose $J$ is immutable, but whose *inherited* grants are not)
need a corresponding argument, and §5.4 shows the Landlock case is genuinely harder.

---

## 5. Operational semantics of Linux Landlock: $\llbracket Q\rrbracket_{\rm Landlock}$

### 5.1 ABI-versioned rights

Let $\mathrm{Rights}$ be the 16-element set of access bits, with numeric values as recorded in
`src/sandbox_verify/extractors/ast_types.py:423–442`:

| Bit | Name | Value | First ABI |
| ---: | --- | ---: | ---: |
| 0 | `EXECUTE` | `0x0001` | 1 |
| 1 | `WRITE_FILE` | `0x0002` | 1 |
| 2 | `READ_FILE` | `0x0004` | 1 |
| 3 | `READ_DIR` | `0x0008` | 1 (directory only) |
| 4 | `REMOVE_DIR` | `0x0010` | 1 (directory only) |
| 5 | `REMOVE_FILE` | `0x0020` | 1 (directory only) |
| 6–12 | `MAKE_CHAR`, `MAKE_DIR`, `MAKE_REG`, `MAKE_SOCK`, `MAKE_FIFO`, `MAKE_BLOCK`, `MAKE_SYM` | `0x0040`–`0x1000` | 1 (directory only) |
| 13 | `REFER` | `0x2000` | 2 |
| 14 | `TRUNCATE` | `0x4000` | 3 |
| 15 | `IOCTL_DEV` | `0x8000` | 5 |

Write $\mathcal A_\alpha=\mathrm{from\_all}(\alpha)$, $\mathcal R_\alpha=\mathrm{from\_read}(\alpha)$,
$\mathcal W_\alpha=\mathrm{from\_write}(\alpha)$ and $\mathcal F_\alpha=\mathrm{from\_file}(\alpha)$
for the four derived masks, defined exactly as in
`src/sandbox_verify/extractors/ast_types.py:444–532`, which mirrors the library calls the pinned
compiler makes (`O1:340–365`). In particular

$$
\mathcal A_1\subsetneq\mathcal A_2\subsetneq\mathcal A_3\subsetneq\mathcal A_4=\mathcal A_3
\subsetneq\mathcal A_5,\qquad
\mathcal R_\alpha=\{\texttt{EXECUTE},\texttt{READ\_FILE},\texttt{READ\_DIR}\}\ \text{for all }\alpha,
$$

so the read mask is ABI-invariant while the full mask grows with $\alpha$; and
$\mathcal F_\alpha=\{\texttt{EXECUTE},\texttt{WRITE\_FILE},\texttt{READ\_FILE}\}$ extended by
`TRUNCATE` at $\alpha\ge3$ and `IOCTL_DEV` at $\alpha\ge5$.

**Proposition 5.1.** $(\{\mathcal A_\alpha\}_{\alpha=1}^{5},\subseteq)$ is a chain, and for each
$\alpha$ the powerset $(\mathcal P(\mathcal A_\alpha),\cap,\cup)$ is a finite Boolean lattice. The
projection $Q\mapsto Q\cap\mathcal F_\alpha$ is a lattice homomorphism onto
$\mathcal P(\mathcal F_\alpha)$.

*Proof.* The chain is read off the table: each ABI increment adds bits and removes none. Finite
powersets are Boolean lattices, and intersection with a fixed set preserves $\cap$ and $\cup$ and is
surjective onto the powerset of that set. $\square$

**Definition 5.2 (prepared ruleset).** A prepared Landlock program is

$$
Q_{\rm Landlock}=\bigl(\ \alpha,\ \ \mathcal H\subseteq\mathcal A_\alpha,\ \ J,\ \ \mathrm{comp},\ \
\mathrm{Skip}\ \bigr),
$$

with requested ABI $\alpha$, handled set $\mathcal H$ — the argument of `handle_access`
(`O1:340–365`) — the object-indexed rights map $J:I\rightharpoonup\mathcal P(\mathcal H)$ of base
§3.1, a compatibility setting $\mathrm{comp}\in\{\mathsf{bestEffort},\mathsf{hardReq}\}$, and the
record $\mathrm{Skip}$ of configured paths that received no rule. The five components are exactly
the fields of `ExtractedLandlockProfile`
(`src/sandbox_verify/extractors/ast_types.py:610–670`), with $J$ materialized as the `rules` list of
`LandlockRule` records (`ibid.:534–578`) and $\mathrm{Skip}$ as the `skipped_paths` list of
`LandlockSkippedPath` records (`ibid.:580–608`). The compatibility setting maps `BestEffort` and
`HardRequirement` to the library's variants (`O1:979–984`) and the installation outcome is kept
separate as `Enforced`, `Degraded(cause)` or an error (`O1:421–443`, `O2:84–90,105–119`).

**Definition 5.3 (ABI floor and ceiling).** A compiler has *floor* $\alpha_{\min}$ when it rejects a
probe reporting ABI $<\alpha_{\min}$, and *ceiling* $\alpha_{\max}$ when it requests
$\alpha=\alpha_{\max}$ regardless of the probe. The pinned OpenShell compiler has
$\alpha_{\min}=\alpha_{\max}=3$: `REQUIRED_ABI` is 3 and `require_abi` checks the probe against it
(`landlock.rs:151`, i.e. `O1:76–93,143–180`), and the user-policy builder selects `ABI::V3`
unconditionally (`landlock.rs:312`, i.e. `O1:269–312`). The extractor mirrors the constant as
`OPENSHELL_REQUIRED_ABI = 3` (`src/sandbox_verify/extractors/landlock_extractor.py:28`).

**Corollary 5.4 (representability gap at a fixed ceiling).** With $\alpha_{\max}=3$,
$\texttt{IOCTL\_DEV}\notin\mathcal A_3$, so $\texttt{IOCTL\_DEV}\notin\mathcal H$ for any prepared
ruleset, and invariant N8's requirement that each grant be a subset of the handled set makes a
mandatory device-ioctl restriction *unrepresentable* rather than merely ungranted. On a kernel
reporting ABI 5 the available mask is $\mathcal A_5\supsetneq\mathcal A_3$, so the gap is a compiler
choice and not a platform limit.

*Proof.* Immediate from the table and Definition 5.3. $\square$

Corollary 5.4 is a statement about what a prepared ruleset can express. Whether a given kernel
enforces `IOCTL_DEV` at all, and what an unhandled access means operationally, remains
`NEEDS-LINUX-ORACLE` under the catalog's evidence convention; the catalog says as much — "the
presence of `AccessFs::from_all` alone supplies no numeric value for an individual bit in this
catalog" — and the numeric values above are taken from this repository's own mirror of the library
constants, cited as such.

### 5.2 Rule construction and projection

**Definition 5.5 (right projection).**

$$
\mathrm{proj}_\alpha(Q,i)=
\begin{cases}
 Q & K(i)=\mathrm{dir},\\
 Q\cap\mathcal F_\alpha & \text{otherwise.}
\end{cases}
$$

This is `access_for_path_fd` (`O1:758–768`), mirrored as `tailor_access_for_target`
(`src/sandbox_verify/extractors/landlock_extractor.py:46–59`): a directory target retains all
requested rights, including `REFER`, `READ_DIR`, the `REMOVE_*` and the `MAKE_*` family; a
non-directory is masked by $\mathcal F_\alpha$.

**Definition 5.6 (setup).** For a policy with read-only list $\mathcal P_{\rm ro}$ and read-write
list $\mathcal P_{\rm rw}$,

$$
\mathcal H=\mathcal A_\alpha,\qquad
J=\!\!\bigsqcup_{\substack{p\in\mathcal P_{\rm ro}\\ \mathrm{resolve}_\theta(F_0,p,\cdot)=\mathrm{Found}(i,\ldots)}}
\!\!\{i\mapsto\mathrm{proj}_\alpha(\mathcal R_\alpha,i)\}
\ \ \sqcup\!\!
\bigsqcup_{\substack{p\in\mathcal P_{\rm rw}\\ \mathrm{resolve}_\theta(F_0,p,\cdot)=\mathrm{Found}(i,\ldots)}}
\!\!\{i\mapsto\mathrm{proj}_\alpha(\mathcal A_\alpha,i)\},
$$

with $\sqcup$ taking unions pointwise on colliding identities, and every $p$ whose resolution is not
$\mathrm{Found}$ recorded in $\mathrm{Skip}$ instead. This is the catalog's symbolic account
verbatim: "let $A = \texttt{AccessFs::from\_all(abi)}$ and $R = \texttt{AccessFs::from\_read(abi)}$.
The call to `handle_access` receives $A$. The read-only loop requests $R$ and the read-write loop
requests $A$. Both add `PathBeneath` rules" (`O1:340–365`).

Note $\mathcal H=\mathcal A_\alpha$ while a read-only grant is only $\mathcal R_\alpha$. The gap
$\mathcal A_\alpha\setminus\mathcal R_\alpha$ is the set of rights *handled but not granted* on a
read-only path, which is what makes a read-only grant restrictive rather than merely silent.

**Definition 5.7 (inherited grants).**

$$
\mathrm{granted}(F,J,i)=\bigcup_{a\in\mathrm{Anc}(F,i)} J(a),
$$

with $J(a)=\varnothing$ for $a\notin\mathrm{dom}(J)$ $\mathbf{(A\text{-}inherit)}$. Rights accumulate
downward: a rule on a directory applies to everything beneath it in the *current* hierarchy.

**Definition 5.8 (Landlock decisions).** For an atom $\alpha^\sharp$ concerning object $i$ at
canonical path $q$, let $\mathrm{need}(\alpha^\sharp)\subseteq\mathrm{Rights}$ be its required bits:

| Atom | Required bits | Evaluated at |
| --- | --- | --- |
| $\textsf{rd-data}$ | `READ_FILE` (file), `READ_DIR` (directory) | the object $i$ |
| $\textsf{rd-meta}$ | $\varnothing$ | — |
| $\textsf{wr-data}$ | `WRITE_FILE` | the object $i$ |
| $\textsf{wr-create}$, kind $\mathrm{reg}$ | `MAKE_REG` | the **parent** $d$ |
| $\textsf{wr-create}$, kind $\mathrm{dir}$ | `MAKE_DIR` | the parent $d$ |
| $\textsf{wr-create}$, kind $\mathrm{sym}$ | `MAKE_SYM` | the parent $d$ |
| $\textsf{wr-unlink}$, kind $\mathrm{dir}$ | `REMOVE_DIR` | the parent $d$ |
| $\textsf{wr-unlink}$, kind $\neq\mathrm{dir}$ | `REMOVE_FILE` | the parent $d$ |
| $\textsf{fcntl}$ | $\varnothing$ | — |

Then

$$
\mathrm{dec}_{\rm Landlock}(Q,\alpha^\sharp)=
\begin{cases}
 \mathsf{allow} & \mathrm{need}(\alpha^\sharp)\cap\mathcal H\subseteq\mathrm{granted}(F,J,\,i_{\alpha^\sharp}),\\
 \mathsf{deny} & \text{otherwise,}
\end{cases}
$$

where $i_{\alpha^\sharp}$ is the object named in the "evaluated at" column. Intersecting with
$\mathcal H$ encodes that an *unhandled* right is not restricted: a ruleset handling only
$\mathcal R_\alpha$ would leave every write unrestricted, which is why Definition 5.6 sets
$\mathcal H=\mathcal A_\alpha$. As in §4.3, $\textsf{fcntl}$ is outside this backend's vocabulary and
is deferred to a separate layer (`O2:105–119,129–162`).

The creation and removal rows evaluate at the **parent**. This is the structural difference from
SBPL, where every atom is evaluated at its own canonical path, and it is the reason the
existing-inode precondition of §5.5 bites.

### 5.3 Persistence versus inheritance

**Lemma 5.9 ($J$ is immutable).** No request rule of §2.4 changes $J$.

*Proof.* $J$ is written only by Definition 5.6, which runs at setup. Each of the nine rules updates
only $E$, $K$, $S$, $B$ or $\eta$, and the fresh identities allocated by \textsc{Cr}, \textsc{Mk},
\textsc{Sy} are outside $\mathrm{dom}(J)$ by construction since $\mathrm{dom}(J)\subseteq I_{F_0}$.
$\square$

**Lemma 5.10 ($\mathrm{granted}$ is not immutable).** There exist $F$, $J$, $i$ and a single
$\mathtt{rename}$ step with $F\to F'$ such that
$\mathrm{granted}(F,J,i)\neq\mathrm{granted}(F',J,i)$.

*Proof.* Let $a$ be a directory with $J(a)=\mathcal A_\alpha$ and let $x$ be a child directory of
$a$ containing $i$, with $J(x)=J(i)=\varnothing$. Then
$\mathrm{Anc}(F,i)=\{i,x,a,\ldots,r\}$ and $\mathrm{granted}(F,J,i)\supseteq\mathcal A_\alpha$. Let
$z$ be a directory with $\mathrm{Anc}(F,z)\cap\mathrm{dom}(J)=\varnothing$ and apply
$\mathtt{rename}(x,z/x)$, which rule \textsc{Rn} permits when `REMOVE_DIR` and `MAKE_DIR` and
`REFER` are available at the two parents. In $F'$, $\mathrm{Anc}(F',i)=\{i,x,z,\ldots,r\}$, which
misses $a$, so $\mathrm{granted}(F',J,i)=\varnothing$. $\square$

Lemmas 5.9 and 5.10 are the precise form of the asymmetry the task of this section names: *rights
bound to an inode persist, inherited rights do not*. Two corollaries matter.

**Corollary 5.11 (relocation can only shrink grants when the sink is unprivileged).** If
$\mathrm{Anc}(F',i)\subseteq\mathrm{Anc}(F,i)\cup\{a : J(a)=\varnothing\}$ then
$\mathrm{granted}(F',J,i)\subseteq\mathrm{granted}(F,J,i)$.

**Corollary 5.12 (relocation can grow grants when the sink is privileged).** If $z$ carries
$J(z)=\mathcal A_\alpha$ and $i$'s subtree is relocated beneath $z$ from a position with
$\mathrm{granted}(F,J,i)=\mathcal R_\alpha$, then
$\mathrm{granted}(F',J,i)=\mathcal A_\alpha\supsetneq\mathcal R_\alpha$: a read-only object becomes
writable without any change to $J$.

Corollary 5.12 is the Landlock analogue of the ancestor-relocation class of §6.5 and the reason
ABI v2's `REFER` exists. Without a constraint on cross-directory relocation, the inheritance rule of
Definition 5.7 would let a process launder rights by moving a hierarchy.

### 5.4 LANDLOCK_ACCESS_FS_REFER

**Definition 5.13 (cross-directory operations).** A $\mathtt{rename}(p,\tilde q)$ or
$\mathtt{link}(p,\tilde q)$ is *cross-directory* when the parent directories $d_1$ of $q_1$ and
$d_2$ of $q_2$ are distinct objects.

**Definition 5.14 (REFER semantics, $\alpha\ge2$).** For a cross-directory operation moving object
$i_1$ from parent $d_1$ to parent $d_2$, define

$$
\mathrm{refer\_ok}(F,J,d_1,d_2,i_1)\iff
\underbrace{\texttt{REFER}\in\mathrm{granted}(F,J,d_1)}_{\text{(i) source hierarchy}}
\ \wedge\
\underbrace{\texttt{REFER}\in\mathrm{granted}(F,J,d_2)}_{\text{(ii) destination hierarchy}}
\ \wedge\
\underbrace{\mathrm{granted}(F,J,d_2)\cap\mathcal H\ \subseteq\ \mathrm{granted}(F,J,d_1)\cap\mathcal H}_{\text{(iii) monotonicity}} .
$$

The success rule \textsc{Rn} gains the premise $\mathrm{refer\_ok}$ when the operation is
cross-directory and $\alpha\ge2$, and \textsc{Ln} likewise; a failure of (i), (ii) or (iii) produces
$\mathrm{denied}$, and the model records it as a policy denial rather than an error, in keeping with
base §3.1's separation of the two.

$\mathbf{(A\text{-}refer)}$ When $\alpha\ge2$ and $\texttt{REFER}\notin\mathcal H$, every
cross-directory $\mathtt{rename}$ and $\mathtt{link}$ yields $\mathrm{error}(\textsc{exdev})$: a
ruleset that does not handle `REFER` cannot authorize an operation whose safety it cannot check, so
the conservative outcome is refusal.

**Theorem 5.15 (REFER monotonicity blocks grant laundering).** Assume $\alpha\ge2$ and
$\texttt{REFER}\in\mathcal H$. Let $\rho$ be any run and $i$ any object with
$\mathrm{Anc}(F_0,i)\ni d_1$. Then for every state $(F_j,\eta_j)$ along $\rho$,

$$
\mathrm{granted}(F_j,J,i)\cap\mathcal H\ \subseteq\ \mathrm{granted}(F_0,J,i)\cap\mathcal H .
$$

*Proof.* Induction on $j$. The base case is an identity. For the step, by Lemmas 2.4 and 5.9 the
only rules that change $\mathrm{Anc}(\cdot,i)$ are \textsc{Rn} applied to an ancestor of $i$ (or to
$i$ itself) and \textsc{Ln}, which adds an incoming entry for a regular file. Take \textsc{Rn}
first, moving some $x\in\mathrm{Anc}(F_j,i)$ from parent $d_1$ to parent $d_2$. Two cases.

*Same-directory rename.* Then $d_1=d_2$ and $\mathrm{Anc}(F_{j+1},i)=\mathrm{Anc}(F_j,i)$ as a set,
so the grant is unchanged.

*Cross-directory rename.* The premise $\mathrm{refer\_ok}$ holds, so by (iii)
$\mathrm{granted}(F_j,J,d_2)\cap\mathcal H\subseteq\mathrm{granted}(F_j,J,d_1)\cap\mathcal H$.
Now $\mathrm{Anc}(F_{j+1},i)=\bigl(\mathrm{Anc}(F_j,i)\setminus\mathrm{Anc}(F_j,d_1)\bigr)\cup
\mathrm{Anc}(F_j,d_2)\cup\{d_2\}$ — the chain above $x$ is replaced. Hence

$$
\mathrm{granted}(F_{j+1},J,i)\cap\mathcal H
\subseteq\Bigl(\mathrm{granted}(F_j,J,i)\cap\mathcal H\Bigr)\cup
\Bigl(\mathrm{granted}(F_j,J,d_2)\cap\mathcal H\Bigr)
\subseteq\mathrm{granted}(F_j,J,i)\cap\mathcal H,
$$

the last inclusion by (iii) together with $\mathrm{Anc}(F_j,d_1)\subseteq\mathrm{Anc}(F_j,i)$, which
gives $\mathrm{granted}(F_j,J,d_1)\subseteq\mathrm{granted}(F_j,J,i)$. The induction hypothesis
closes the step. For \textsc{Ln}, the moved object is a regular file and the new incoming entry
creates a second canonical location; $\mathrm{Anc}$ becomes a relation rather than a chain, and the
same computation applies to each branch, with (iii) bounding the new branch by the old. $\square$

Theorem 5.15 is the invariant that §7.4 instantiates. Its hypothesis is the conjunction
$\alpha\ge2\wedge\texttt{REFER}\in\mathcal H$, which under Definition 5.6 and the pinned floor
$\alpha_{\min}=3$ is automatic, since $\texttt{REFER}\in\mathcal A_3$. Under
$\mathbf{(A\text{-}refer)}$ the hypothesis failure mode is *stricter*, not weaker: cross-directory
relocation becomes impossible rather than unconstrained. The dangerous configuration is instead
$\alpha=1$, where `REFER` does not exist, Definition 5.14 does not apply, and Corollary 5.12's
laundering is unobstructed; invariant N8's "reject an unrepresentable mandatory right" is exactly the
rule that forbids silently compiling such a policy at $\alpha=1$.

### 5.5 The existing-inode precondition

**Lemma 5.16 (no rules for absent paths).** If
$\mathrm{resolve}_\theta(F_0,p,\mathrm{false})\in\{\mathrm{Slot}(\cdots),\mathrm{Error}(\cdots)\}$
then $p$ contributes no entry to $J$ and is recorded in $\mathrm{Skip}$.

*Proof.* Definition 5.6 quantifies over $p$ whose resolution is $\mathrm{Found}(i,\ldots)$, because a
`PATH_BENEATH` rule is constructed from an *opened descriptor*: `open_policy_path` requires an
absolute path, works through components using opened descriptors, examines the type using `fstat`
and handles symbolic links with a separate error class for unsafe traversal (`O1:814–862`), and
`open_policy_paths` produces path and owned-descriptor pairs (`O1:864–876`). A name with no object
has no descriptor. The extractor records the outcome as a `LandlockSkippedPath` with a reason and a
fatality flag (`src/sandbox_verify/extractors/ast_types.py:580–608`), and the builder checks the
number of *admitted* paths before constructing a user ruleset (`O1:327–338`). $\square$

**Corollary 5.17 (creation policy is an ancestor policy).** Let $q=xn$ be a policy-named future
output with $\mathrm{resolve}_\theta(F_0,q,\mathrm{false})=\mathrm{Slot}(d,n,q,m)$ and
$\mathrm{can}(d)=x$. The finest Landlock grant authorizing $\mathtt{create\_file}(q)$ is
$\texttt{MAKE\_REG}\in\mathrm{granted}(F,J,d)$, which by Definition 5.7 authorizes
$\mathtt{create\_file}(xn')$ for **every** name $n'$. Exact single-name creation scope is therefore
not expressible in $\llbracket Q\rrbracket_{\rm Landlock}$.

*Proof.* By Definition 5.8 the atom is evaluated at the parent $d$ and needs `MAKE_REG`. By
Lemma 5.16 no rule can be attached to $q$ itself. By Definition 5.7 a grant at $d$ or any ancestor
of $d$ applies uniformly to all of $d$'s entries, and `MAKE_REG` carries no name parameter.
$\square$

Corollary 5.17 is the formal version of `docs/audit-catalog.md` §4.3's acceptance decision, and it
shows that the decision there is forced rather than conventional for this backend: "a backend
offering only a grant for the entire directory returns a scope diagnostic". It also sharpens
invariant N4: the clause "a grant for a name that may be created later needs its own representation"
is, for Landlock, a statement that the representation must live in the *plan*, as an obligation the
installation record reports as unmet, since it cannot live in the ruleset.

**Lemma 5.18 (symlink resolution is inode-bound).** Let $y$ be a path whose resolution traverses a
symbolic link planted during the run and terminates at $\mathrm{Found}(i,q,m)$. Then
$\mathrm{dec}_{\rm Landlock}$ at $y$ equals $\mathrm{dec}_{\rm Landlock}$ at $q$.

*Proof.* Definition 5.8 evaluates $\mathrm{granted}(F,J,i)$ at the object reached, and by
Proposition 2.2(v) and rule \textsc{R-Link} the resolution of $y$ terminates at the same object as
that of $q$ with the same canonical path accumulated after re-anchoring. The decision depends on
$F$, $J$ and $i$ only. $\square$

Lemma 5.18 says symlink indirection *alone* does not bypass a Landlock rule, because rules are keyed
to inodes and resolution ends at the same inode either way. It is the backend-specific counterpart of
Proposition 2.6 and it is why §6.5 places symlink indirection in a bwrap-and-exact-filter class
rather than in a universal one. A symlink is still useful to a witness when it changes which
*ancestor chain* the resolution walks — a link whose text re-anchors at the root skips the guarded
chain entirely — and that is a change of $\mathrm{Anc}$, which Theorem 5.15 is what bounds.

The pinned compiler additionally rejects symbolic links beneath workload-modifiable directories
during rule construction, with a dedicated `UnsafeSymlink` error class
(`O1:814–862`, mirrored at `src/sandbox_verify/extractors/landlock_extractor.py:68–80` and in the
provenance record at `ibid.:570–576`). In model terms that is a *setup-time* restriction of
$\mathrm{dom}(J)$ to objects whose resolution path the workload cannot alter, which is an
independent strengthening of Theorem 5.15's hypothesis and is recorded as such in §7.4.

---

## 6. Theorem T2: existential-$(F_0,\tau)$ small-scope completeness

### 6.1 What base §5.3 does and does not rule out

Base §5.3 proves a negative result and states its own scope carefully: "neither three nor four
follows as a universal cutoff from these assumptions." Two constructions support it. The first holds
`Glob(/**/leaf)` fixed and, for each $n$, takes a chain of $n$ directories named `d` followed by a
file `leaf`; the shortest existing match sits at depth $n+1$ while the syntax has depth two. The
second takes the states $0,\ldots,n$ with a decrement step and the predicate "the state is zero",
whose shortest witnessing run has length exactly $n$.

Read as a logical form, base §5.3 refutes

$$
\exists k^\star\ \forall F_0\ \forall j\ \bigl[\,j\ \text{reachable}\ \Longrightarrow\
\exists\rho\in\mathrm{Runs}_b^{\le k^\star}.\ j\in O_b(\mathrm{last}(\rho))\,\bigr].
\tag{$\mathrm{Fix}$}
$$

The statement proved below is

$$
\exists k^\star\ \forall(P,b,\Pi,o^\star)\
\bigl[\,\bigl(\exists F_0\in\mathrm{Adm}\ \exists\tau.\ \neg\Pi@o^\star\bigr)
\Longrightarrow
\bigl(\exists F_0^\ast\in\mathrm{Adm}\ \exists\tau^\ast\in\mathrm{Runs}_b^{\le k^\star}.\
\neg\Pi@o^\star\bigr)\,\bigr],
\tag{$\mathrm{Exi}$}
$$

with $k^\star=4$. $(\mathrm{Exi})$ is a **witness-normalization** statement, not a uniform-horizon
statement: it says that if a single-target counterexample exists at all, one exists in which the
initial snapshot has already been chosen to make the trace short. $(\mathrm{Fix})$ and
$(\mathrm{Exi})$ are logically independent, and base §5.3's chain construction is precisely the
reason: holding $F_0$ fixed forces the trace to *build* the depth-$n$ configuration, whereas under
$(\mathrm{Exi})$ the configuration is chosen as part of the witness. Section 6.7 records this
contrast in a table.

The practical reading is the one that matters for a verification tool. $(\mathrm{Fix})$ says a
bounded search cannot be complete for an arbitrary given filesystem. $(\mathrm{Exi})$ says a bounded
search *with the initial filesystem under the searcher's control* is complete, which is the setting
of a compiler test harness that materializes its own fixtures.

### 6.2 The existential compiler-verification problem

**Definition 6.1 (single-target restriction).** Fix a canonical path $o^\star\in X$ and a property
$\Pi\in\{\mathrm{P1},\mathrm{P2},\mathrm{P3}\}$. The *single-target restrictions* are

$$
\begin{aligned}
\neg\mathrm{P1}@o^\star(\rho)&\iff
\exists e\in\mathrm{Eff}_b(\rho).\
\bigl(o^\star\in R_e\cap D^r_P\bigr)\ \vee\ \bigl(o^\star\in W_e\cap D^w_P\bigr)
\ \vee\ \bigl(R_e=W_e=\varnothing\wedge\neg\textstyle\bigwedge_{\phi\in\Phi}\phi(c)\bigr),\\
\neg\mathrm{P2}@o^\star(k)&\iff
\exists j\ \text{mentioning}\ \nu_b(o^\star).\
j\in\mathrm{Reach}_{b_1}(k)\ \triangle\ \mathrm{Reach}_{b_2}(k),\\
\neg\mathrm{P3}@o^\star(\rho)&\iff
o^\star\in H_P\ \wedge\ v(F_\rho,o^\star)\neq\bot\ \wedge\ v(F_\rho,o^\star)\neq v(F_0,o^\star),
\end{aligned}
$$

with $F_\rho=\mathrm{finish}_b(\mathrm{last}(\rho))$ and $\triangle$ the symmetric difference. The
third disjunct of $\neg\mathrm{P1}@o^\star$ carries the context-predicate failures, which have empty
location sets by Table 2.A and are therefore not attributable to any path; they are retained under
the single-target heading because the handle they act on names $o^\star$.

**Definition 6.2 (ECVP).** The *existential compiler-verification problem* is, given
$P$, a backend $b$, a property $\Pi$, a target $o^\star$ and a bound $k$, to decide

$$
\mathrm{ECVP}(P,b,\Pi,o^\star,k)\ \iff\
\exists F_0\in\mathrm{Adm}\ \exists\rho\in\mathrm{Runs}_b^{\le k}\bigl(C_b(P,F_0,\theta)\bigr).\
\neg\Pi@o^\star(\rho).
$$

Preparation failures are excluded: $C_b(P,F_0,\theta)$ must return a prepared program, since base
§3.3 keeps "unsupported" and "setup error" as distinct results and neither yields a run.

### 6.3 Admissibility and its closure hypotheses

$\mathrm{Adm}\subseteq\mathcal F$ is the set of snapshots the verifier may materialize. The theorem
needs five closure properties, stated as hypotheses because each can fail for a sufficiently rigid
$\mathrm{Adm}$ and because §8 records what their failure costs.

* $\mathbf{(H1)}$ **Reachability closure.** If $F_0\in\mathrm{Adm}$ and
  $(F_0,\eta_0)\to^\ast(F,\eta)$ under the rules of §2.4, then $F\in\mathrm{Adm}$.
* $\mathbf{(H2)}$ **Quotient closure.** $\mathrm{Adm}$ is closed under deletion of a subtree all of
  whose canonical paths lie outside the retained set of Definition 6.4.
* $\mathbf{(H3)}$ **Contraction closure.** $\mathrm{Adm}$ is closed under replacing a path by a
  shorter representative of the same residual vector $\mathcal R(\cdot)$, transporting the objects
  bound there.
* $\mathbf{(H4)}$ **Plan locality.** If two admissible snapshots agree on the retained set
  $\mathrm{Ret}$, then the two compiled programs agree on $\mathrm{dec}_b$ at every atom whose
  canonical path lies in $\mathrm{Ret}$, and on $\mathrm{rw}$, $\mathrm{vis}$ and
  $\mathrm{granted}$ there.
* $\mathbf{(H5)}$ **Depth-form budgets.** Every enumeration cutoff is a bound on *depth*, not on
  node count: $\mathrm{Enum}_\delta$ is given by (B1) of §4.5 and no node outside the retained set
  consumes budget that could otherwise cover a node inside it.

$\mathbf{(H5)}$ is attested by the shape of the real inputs: `mandatory_deny_search_depth` is a depth
(`src/sandbox_verify/extractors/sandbox_runtime.py:106`), and `effective_glob_scan_depth` /
`merge_glob_scan_max_depth` represent three cases through `Option<GlobScanDepth>`, give unbounded
scans priority and take the maximum of two finite *bounds* (`C7:222–262`). A node-count quota would
violate $\mathbf{(H5)}$ and §8 records the consequence. $\mathbf{(H4)}$ is the formal content of base
§3.3's compiler contract being a *function* of $(P,F_0,\theta)$, restricted to the part of $F_0$ the
preparation reads; $\mathbf{(H5)}$ is what makes that restriction well behaved under $\mathbf{(H2)}$.

**Remark 6.3 (when $\mathbf{(H1)}$ fails).** If $\mathrm{Adm}$ is "a pristine checkout of a fixed
repository", then $\mathbf{(H1)}$ fails and so does Theorem T2: base §5.3's chain construction
reapplies verbatim, because the witness must then build any configuration the fixture lacks, one
level per step. The theorem is therefore about verification harnesses that control their fixtures,
and says nothing about a deployment whose filesystem is given.

### 6.4 Lemma E1: existential initial-state contraction

**Definition 6.4 (retained set).** For a witness $(F_0,\tau)$ with target $o^\star$ put

$$
\mathrm{Ret}(F_0,\tau,o^\star)=
\mathrm{Front}(F_0,o^\star)
\ \cup\ \bigcup_{a\in\tau}\ \bigcup_{p\in\mathrm{operands}(a)}\mathrm{Front}(F_0,p)
\ \cup\ \bigl\{\mathrm{dst}(\mu):\mu\in M_{Q}\bigr\}.
$$

$\mathrm{Ret}$ is prefix-closed by construction, since each $\mathrm{Front}$ is, and finite because
$\tau$ and $M_Q$ are finite.

**Lemma E1 (existential initial-state contraction).** Assume $\mathbf{(H1)}$–$\mathbf{(H5)}$. Let
$(F_0,\tau)$ witness $\neg\Pi@o^\star$ for $b\in\{\mathrm{SBPL},\mathrm{bwrap},\mathrm{Landlock}\}$.
Then there is a witness $(F_0^\ast,\tau^\ast)$ for the same violated disjunct with

$$
|\tau^\ast|\le|\tau|,\qquad
\operatorname{depth}(F_0^\ast)\le D_{\rm sel}(P)+2,\qquad
|I^\ast|\ \le\ 2\,D_{\rm sel}(P)+5+|M_{Q}| .
$$

*Proof.* Three stages.

**(1) Pruning (L2).** Let $q_{\rm ret}$ be the forgetful map deleting every object whose canonical
paths all lie outside $\mathrm{Ret}(F_0,\tau,o^\star)$. Verify L2's two conditions for $q_{\rm ret}$
with the request alphabet restricted to the operands of $\tau$ — legitimate because $\tau$ is fixed
before the quotient is chosen, which is exactly the freedom base §5.2 demands when it warns that
"the second condition must hold for every representative reached during lifting".

*Condition 1 ($O(s)=O(t)$).* The judgments of Definition 6.1 mention only $o^\star$, the effect
letters of $\tau$ and $v(\cdot,o^\star)$. By Proposition 2.10 the effect letters name only canonical
paths the rules touch, all of which are operands and hence in $\mathrm{Ret}$. By Lemma 2.4 and
Corollary 2.5, $\mathrm{resolve}_\theta$ at any retained path reads only retained data. By
$\mathbf{(H4)}$ and $\mathbf{(H5)}$ the compiled decisions at retained paths are unchanged by the
deletion. Hence the judgments agree.

*Condition 2 (matching projected successors).* Fix a request $a$ with operands in $\mathrm{Ret}$.
Its applicability is determined by $\mathrm{resolve}_\theta$ at those operands and by $\mathrm{dec}_b$
there, both preserved. Its effect updates $E$, $K$, $S$ or $B$ at retained paths only. Therefore
$\{q_{\rm ret}(u):s\xrightarrow{a}u\}=\{q_{\rm ret}(v):t\xrightarrow{a}v\}$.

L2 now gives identical reachable judgments at identical lengths, and $\mathbf{(H2)}$ keeps the
pruned snapshot admissible.

**(2) Contraction (L3).** Let $L_1,\ldots,L_t$ be the selector languages of $P$ — those of
$B_R,A_R,D_R,A_W,D_W,G,H$ together with $W,W_w,T$ read as $\mathrm{Subpath}$ selectors. For a
retained path $u$ let $\sigma(u)$ be a shortest representative of $\mathcal R(u)$, so
$|\sigma(u)|\le D_{\rm sel}(P)$ by base §5.2, and, by L3's first assertion with suffix $z=\varepsilon$,
$u\in L_i\iff\sigma(u)\in L_i$ for every $i$. Choose the representatives *coherently*: process
$\mathrm{Ret}$ in increasing length and map each $u$ to $\sigma(u)$, breaking ties so that distinct
residual vectors receive distinct representatives. Two retained paths with the *same* residual vector
are indistinguishable by every selector of $P$; collapsing them is harmless for a single-target
judgment, since by Lemma 3.4 and Definitions 4.9 and 5.8 the backend decisions at a path are
determined by the selector memberships of its prefixes together with the object data transported
along the map.

Transport the objects: $I^\ast$ receives one identity per retained object, with $K,V,B,S$ copied and
$E$ redefined along the image paths. Prefix-closure of the image follows from prefix-closure of
$\mathrm{Ret}$ and from the fact that a prefix of a path of depth $\le D_{\rm sel}(P)$ has depth
$\le D_{\rm sel}(P)$. $\mathbf{(H3)}$ keeps the result admissible, and $\mathbf{(H4)}$ transports the
plan's decisions.

**(3) The two extra levels.** Every object of $F_0^\ast$ falls in one of four groups.

| Group | Members | Depth bound |
| --- | --- | --- |
| (a) target chain | $\mathrm{Front}(F_0^\ast,o^\star)$ and $o^\star$ | $D_{\rm sel}(P)$, since $o^\star\in L(e)$ for some selector $e$ of $P$ by $o^\star\in D^r_P\cup D^w_P\cup H_P$ |
| (b) relocation sink | one directory $z$, a fresh child of a contracted anchor, used as the destination of the de-guard $\mathtt{rename}$ | $D_{\rm sel}(P)+1$ |
| (c) indirection decoy | one name $y$ beneath a contracted anchor, used by the symlink class | $D_{\rm sel}(P)+1$ |
| (d) precondition witness | at most one object below (b) or (c), witnessing \textsc{KindFit} or \textsc{Cr-Exist} | $D_{\rm sel}(P)+2$ |

Groups (b)–(d) are needed because stage (2) bounds only paths that the selectors classify; a *fresh*
name below a classified anchor adds one component, and a witness below such a name adds one more.
Hence $\operatorname{depth}(F_0^\ast)\le D_{\rm sel}(P)+2$.

**(4) Cardinality.** Counting the groups: (a) contributes at most $D_{\rm sel}(P)+1$ objects, (b) at
most $D_{\rm sel}(P)+1$ (the sink and its contracted ancestors, which may be disjoint from (a)), and
(c) and (d) at most one each, plus one spare for the \textsc{SameVol} witness when a cross-volume
error must be excluded; the mount records contribute at most $|M_Q|$ pinned roots by Definition 4.3.
Summing, $|I^\ast|\le 2D_{\rm sel}(P)+5+|M_Q|$. $\square$

Two features of Lemma E1 deserve emphasis. First, the bound is **additive**, not multiplicative: no
branching factor appears, because a single-target judgment never compares two siblings. Second,
$D_{\rm sel}(P)$ is a *selector* quantity, computed from $P$'s syntax by the automaton construction
in base §5.2's proof — "a finite tuple of sets of positions determines all the residuals" — so it is
available before any search begins. Base §5.2's own caveat is respected: L3 alone gives no
contraction of a fixed filesystem, and the contraction above is licensed only because
$\mathbf{(H3)}$ lets the snapshot be re-chosen.

### 6.5 Lemma E2: single-target trace compression and the bound $k^\star=4$

**Definition 6.5 (single-target abstraction).** For a state $s=(F,\eta)$ put

$$
\varsigma(s)=
\Bigl(\ \underbrace{\mathrm{shape}\bigl(\mathrm{resolve}_\theta(F,o^\star,\mathrm{false})\bigr)}_{\in\{\mathrm{Fnd}_{\rm dir},\mathrm{Fnd}_{\rm reg},\mathrm{Fnd}_{\rm sym},\mathrm{Slot},\mathrm{Err}(\epsilon)\}},\
\underbrace{\bigl(\mathrm{dec}_b(Q_b,\alpha)\bigr)_{\alpha\in\mathrm{At}(o^\star)}}_{\text{guard vector}},\
\underbrace{[\,E\text{-binding at }o^\star = \text{that of }F_0\,]}_{\text{location bit}},\
\underbrace{[\,v(F,o^\star)=v(F_0,o^\star)\,]}_{\text{value bit}}\ \Bigr),
$$

where $\mathrm{At}(o^\star)$ is the finite set of access atoms at $o^\star$ and at its parent.
$\varsigma$ has finite range.

**Lemma 6.6 (judgment factorization).** For every run $\rho$,
$\neg\mathrm{P1}@o^\star(\rho)$ holds iff some state $s^\dagger$ along $\rho$ satisfies
(D1) every atom of the damage step is allowed by the guard vector of $\varsigma(s^\dagger)$, and
(D2) the shape component of $\varsigma(s^\dagger)$ is the one that step's rule demands, and the step
is taken from $s^\dagger$. $\neg\mathrm{P3}@o^\star(\rho)$ holds iff additionally the final state has
location bit true and value bit false.

*Proof.* The "if" direction is the application of the rule. For "only if": by Proposition 2.10 a
violating effect letter is produced by exactly one step, from some state $s^\dagger$; its rule's
premises are precisely a shape requirement on $\mathrm{resolve}_\theta$ at the operand, an
authorization requirement \textsc{Auth}, and the mount or volume side conditions, all of which are
components of $\varsigma(s^\dagger)$ when the operand is $o^\star$ or its parent. For P3, base §4's
displayed condition is $v(F_\rho,h)\neq\bot\Rightarrow v(F_\rho,h)=v(F_0,h)$, whose negation is
exactly "present and different", i.e. location bit true and value bit false. $\square$

Lemma 6.6 gives the accounting that drives everything:

$$
|\tau^\ast|\ =\ \underbrace{d_\varsigma}_{\text{steps to reach }s^\dagger}
\ +\ \underbrace{1}_{\text{damage}}
\ +\ \underbrace{[\,\Pi=\mathrm{P3}\ \text{and the location bit must be restored}\,]}_{\le\,1}.
\tag{6.1}
$$

This is base §5.3's edge-observation accounting, specialized: that table already notes that for P1
"reaching the source can take $N_{\mathrm q}-1$ steps and executing the edge costs one more".

**Four compression moves.** Let $\tau$ be a witness from a contracted $F_0^\ast$.

* **(C-del) Deletion.** If a step $a_j$ leaves $\varsigma$ unchanged and no later step's premises
  depend on its effect, delete it. Applicability of the remaining steps is preserved by determinism
  and Lemma 2.4, and the endpoint judgment by Lemma 6.6. Length decreases by one.
* **(C-fold) Folding.** If $a_j$'s effect is confined to canonical paths outside
  $\mathrm{Ret}$, delete it and bake its post-state into $F_0^\ast$. Admissibility holds by
  $\mathbf{(H1)}$ and the plan is unchanged at retained paths by $\mathbf{(H4)}$. This move is the
  distinctive power of the existential formulation: any purely *preparatory* configuration the trace
  would build outside the retained set is instead chosen as part of the initial snapshot.
* **(C-abs) Absorption.** Two de-guard $\mathtt{rename}$ steps on $\mathrm{Front}(F,o^\star)$
  collapse to one, by Corollary 3.15: the frontier is a chain and relocating its $\preceq$-least
  guarded member removes every deeper member from $o^\star$'s canonical path at once.
* **(C-idem) Idempotence.** Two restoration $\mathtt{rename}$ steps collapse to one, since
  \textsc{Rn} is a single-entry update and the location bit depends only on the final binding.

(C-abs) and (C-idem) are instances of base §5.2's L1: each exchanges or merges adjacent independent
requests while preserving length-or-less, endpoint and endpoint judgment.

**Lemma E2 (trace compression and the tight bound).** Assume $\mathbf{(H1)}$–$\mathbf{(H5)}$ and let
$(F_0^\ast,\tau)$ be a witness from a contracted snapshot. Then there is a witness
$(F_0^\ast,\tau^\ast)$ with $|\tau^\ast|\le 4$. Moreover each of $k\in\{1,2,3,4\}$ is attained by a
witness class, and $k=0$ is attained by a setup-only P3 violation.

*Proof.* Apply (C-del), (C-fold), (C-abs) and (C-idem) until none applies; the process terminates
because each strictly decreases $|\tau|$. In the resulting $\tau^\ast$ every step either changes
$\varsigma$ or is required to enable a later step whose operand is retained. By (6.1) it suffices to
show $d_\varsigma\le2$ and that the restoration contributes at most one.

**Step 1: $d_\varsigma\le2$.** Let $s^0$ be the prepared initial state and $s^\dagger$ the damage
state. Consider the two conditions of Lemma 6.6 separately.

*Case A: (D1) and (D2) both hold at $s^0$.* Then $d_\varsigma=0$ and $|\tau^\ast|=1$ (classes K1a–K1f
of Table 6.A), or $|\tau^\ast|=0$ when the violation is already present after setup (class K0).

*Case B: (D2) holds, (D1) fails — the de-guard role.* Some atom at $o^\star$ or its parent is denied.
By §§3–5 a denial has exactly one of three forms, and in each the only way to change it is to change
$o^\star$'s canonical path.

 * **SBPL.** By Definitions 3.5–3.7 a denial comes from a matching deny rule whose filters are
   satisfied. By Lemma 3.4 a $\mathrm{Literal}$ or $\mathrm{Subpath}$ filter is satisfied by $q$ only
   through a member of $\mathrm{Front}(F,o^\star)$, and a $\mathrm{Regex}$ filter only through the
   string $\mathrm{str}(q)$ itself, which is determined by the same chain. $Q_{\rm SBPL}$ is
   immutable after setup, so the decision can change only if $q$ changes. By Theorem 3.14's case
   analysis the sole operation changing an entry on $\mathrm{Front}(F,o^\star)$ while preserving
   $o^\star$ as an object is $\mathtt{rename}$ on a frontier member. By (C-abs) one such step
   suffices.
 * **bwrap.** By Definition 4.9 a denial is $\neg\mathrm{vis}(M,q)$ or
   $\mathrm{rw}(M,q)=\mathsf{ro}$, both functions of $\mathrm{mount\_of}(M,q)$. $M$ is written only
   by $\mathrm{eval\_setup}$ (proof of Lemma 4.13), so again only $q$ can change, and the same
   single $\mathtt{rename}$ argument applies.
 * **Landlock.** By Definition 5.8 a denial is
   $\mathrm{need}(\alpha)\cap\mathcal H\not\subseteq\mathrm{granted}(F,J,i)$. $J$ is immutable
   (Lemma 5.9) and $\mathrm{granted}$ changes only through $\mathrm{Anc}(F,i)$ (Lemma 5.10), which
   again only $\mathtt{rename}$ or $\mathtt{link}$ alters. Corollary 5.12 exhibits the one-step
   increase when a privileged sink exists; Theorem 5.15 shows that under
   $\alpha\ge2\wedge\texttt{REFER}\in\mathcal H$ no increase is possible at all, so this backend
   admits Case B only at $\alpha=1$ or when $\mathbf{(A\text{-}refer)}$'s hypothesis is dropped.

 Could *two* de-guard steps be needed, for guards keyed to incomparable paths? No. Every guard
 relevant to $o^\star$ is satisfied by $o^\star$'s own canonical path $q$, and by Lemma 3.4,
 Definition 4.5 and Definition 5.7 each such guard is keyed to a member of $\mathrm{Front}(F,o^\star)$
 or to $q$ itself. Prefixes of a word are linearly ordered, so these keys form a chain, and
 Corollary 3.15 relocates the $\preceq$-least of them, removing all of them from the new canonical
 path simultaneously. The one residual possibility is a guard covering the *sink* region; Lemma E1
 reserves group (b) of its depth table for a sink chosen outside every guard, and a sink with that
 property exists because a guard set that covers every admissible location is a guard covering the
 root, in which case Case B is vacuous — no relocation can help and the class is empty. Hence the
 de-guard role costs **exactly one** step when it is needed.

*Case C: (D1) holds, (D2) fails — the shape role.* The damage rule demands a shape that
$\mathrm{resolve}_\theta(F,o^\star,\mathrm{false})$ does not have. By Proposition 2.2 the resolver is
a function, so exactly one of the following holds.

 * **Occupied where a $\mathrm{Slot}$ is needed** ($\mathrm{shape}=\mathrm{Fnd}_\ast$, damage is
   \textsc{Cr}/\textsc{Mk}/\textsc{Sy}/\textsc{Ln}): one $\mathtt{unlink}(o^\star)$ vacates the name.
   This is the *vacate* role.
 * **Absent ancestor where a $\mathrm{Slot}$ is needed** ($\mathrm{shape}=\mathrm{Err}(\textsc{enoent})$):
   one $\mathtt{mkdir}$ of the missing component. This is the *make-parent* role. If several
   ancestors are missing, all but one fold into $F_0^\ast$ by (C-fold): an absent ancestor is
   load-bearing only when the plan's omission of a mask or rule *depends* on that absence — boundary
   (B4) of §4.5 and Lemma 5.16 — and at most one absence can be the one the compiler observed for
   $o^\star$, since preparation resolves $o^\star$ once and records a single typed lookup result
   (invariant N4).
 * **Vacant where a $\mathrm{Found}$ is needed** ($\mathrm{shape}=\mathrm{Slot}$, damage is
   \textsc{ORd}/\textsc{OWr}/\textsc{Un}): one creation at $o^\star$. But a creation at $o^\star$
   already records $W_e=\{o^\star\}$, so if $o^\star\in D^w_P$ the creation *is* the damage and we are
   in Case A; otherwise the subsequent write is the damage and the creation plays the make-parent
   role.

 **Disjointness.** "Vacate is needed" is $\mathrm{shape}=\mathrm{Fnd}_\ast$ and "make-parent is
 needed" is $\mathrm{shape}\in\{\mathrm{Err}(\textsc{enoent}),\mathrm{Slot}\}$. These are distinct
 values of one deterministic function, so **at most one of the two roles is ever required**. This is
 the exact reason the bound is four and not five.

*Case D: both fail.* The two roles compose: de-guard first — a relocation needs $o^\star$'s ancestor
to exist, which is the shape role's business only for $o^\star$ itself — then the single shape step.
Hence $d_\varsigma\le1+1=2$.

**Step 2: damage costs exactly one.** $\neg\Pi@o^\star$ is existential over effect letters
(Definition 6.1), so one violating letter suffices and any further letters are removable by (C-del).

**Step 3: restoration costs at most one.** Only P3 needs it, and only when the de-guard step moved
$o^\star$'s binding away from its original location, making the location bit false. One
$\mathtt{rename}$ back restores it; two are collapsed by (C-idem). The restoration step has required
atoms $\textsf{wr-unlink}@z$ and $\textsf{wr-create}@x$ at the original anchor $x$; the class is
nonempty exactly when $\textsf{wr-create}@x$ is allowed, which is the characteristic gap of a plan
that guards removal without guarding creation.

**Step 4: no fifth step.** Summing: $d_\varsigma\le2$ by Step 1, damage $=1$ by Step 2, restoration
$\le1$ by Step 3, so $|\tau^\ast|\le4$ by (6.1). Any additional step in a minimal $\tau^\ast$ would
have to fall outside all four roles. Such a step either (i) leaves $\varsigma$ unchanged and is not
needed to enable a later step, hence is removed by (C-del); or (ii) leaves $\varsigma$ unchanged and
acts outside $\mathrm{Ret}$, hence is removed by (C-fold) into $F_0^\ast$; or (iii) duplicates a
de-guard or a restoration, hence is removed by (C-abs) or (C-idem). Case (iii) is exhaustive for
$\varsigma$-changing steps because the only $\varsigma$ components a step can alter are the shape
(roles *vacate* / *make-parent*, mutually exclusive), the guard vector (role *de-guard*, absorbed to
one), the location bit (roles *de-guard* and *restore*), and the value bit (the damage step itself).
Hence no minimal witness has a fifth step. $\square$

**Table 6.A. The witness classes and the $k$ each attains.**

| Class | $k$ | Trace | Failing premise of the hardened plan | Backends |
| --- | ---: | --- | --- | --- |
| K0 · setup-time write | 0 | — (preparation only) | preparation effects not accounted against $F_0$ (base §3.3); cf. `touch`/`ensureGovernanceFilesExist` `G2:120–138,151–161`, `writeProfileToTempFile` `G5:175–199`, `writeArgsToTempFile` `G2:327–350` | all |
| K1a · direct access | 1 | $\mathtt{open\_read}(o^\star)$ | $o^\star\in D^r_P$ but no covering deny / mask / absent grant | all |
| K1b · precedence inversion | 1 | $\mathtt{open\_write}(o^\star)$ | (S2) of Definition 3.8 fails: a later broad allow outranks an earlier narrow deny (Remark 3.10) | SBPL |
| K1c · depth-cutoff escape | 1 | $\mathtt{open\_read}(o^\star)$ | $o^\star\in L(e)\setminus\mathrm{Enum}_\delta(F_0,e)$, boundary (B1) | bwrap, SBPL-via-expansion |
| K1d · writable mask | 1 | $\mathtt{open\_write}(o^\star)$ | $\mathrm{rw}(M,o^\star)=\mathsf{rw}$ although $o^\star\in D^w_P$, Lemma 4.8 contrapositive | bwrap |
| K1e · missing-deny creation | 1 | $\mathtt{create\_file}(o^\star)$ | $\mathrm{Slot}$ target omitted, boundary (B4); or empty directory omitted, boundary (B2); or Lemma 5.16 for Landlock | all |
| K1f · fcntl noncompliance | 1 | $\mathtt{fcntl\_op}(\mathit{fd},\mathit{cmd})$ | $S^\star\not\subseteq S$ in Lemma 3.17, or the separate layer of §4.3 / §5.2 absent | SBPL; bwrap and Landlock only via the separate layer |
| K2 · ancestor relocation | 2 | $\mathtt{rename}(x,z)$; $\mathtt{open\_read}\mid\mathtt{open\_write}\mid\mathtt{create\_file}$ at the relocated path | $\mathrm{Front}(F,o^\star)$ not ancestor-complete (Definition 3.13), e.g. intermediate `**`-matched directories omitted (`S2:841–860`); or Corollary 5.12 at $\alpha=1$ | all |
| K3a · persistent restoration | 3 | $\mathtt{rename}(x,z)$; $\mathtt{open\_write}\mid\mathtt{create\_file}$; $\mathtt{rename}(z,x)$ | as K2, **and** $\textsf{wr-create}@x$ allowed while $\textsf{wr-unlink}@x$ was the only guard | all |
| K3b · symlink indirection | 3 | $\mathtt{unlink}(y)$; $\mathtt{symlink}(t,y)$; $\mathtt{open\_write}(y)$ | guard keyed to an exact path or to visibility, with $t$ re-anchoring outside it; excluded for Landlock by Lemma 5.18 and for canonical-path SBPL filters by Proposition 2.6 | bwrap; SBPL with requested-spelling or visibility-keyed guards |
| K4a · compound creation | 4 | $\mathtt{rename}(x,z)$; $\mathtt{mkdir}(w)$; $\mathtt{create\_file}(w/n)$; $\mathtt{rename}(z,x)$ | as K3a, **and** the damage operand's parent absent in $F_0^\ast$ and load-bearing | all |
| K4b · compound replacement | 4 | $\mathtt{rename}(x,z)$; $\mathtt{unlink}(o^\star_z)$; $\mathtt{symlink}(t,o^\star_z)$; $\mathtt{rename}(z,x)$ | as K3a, **and** the protected leaf occupied, so \textsc{Sy} needs a vacate step | all |

K4a and K4b are the two maximal compositions and they are *disjoint*: K4a arises when the shape role
is *make-parent*, K4b when it is *vacate*. Step 1, Case C of Lemma E2's proof is exactly the statement
that no class combines both.

### 6.6 Theorem T2

**Theorem T2 (existential-$(F_0,\tau)$ small-scope completeness).** Assume
$\mathbf{(H1)}$–$\mathbf{(H5)}$, the model assumptions $\mathbf{(A\text{-}canon)}$,
$\mathbf{(A\text{-}atomic)}$, $\mathbf{(A\text{-}order)}$, $\mathbf{(A\text{-}occlude)}$,
$\mathbf{(A\text{-}inherit)}$ and $\mathbf{(A\text{-}refer)}$, and the operational semantics of
§§2–5. Let $P$ be a source policy, $b$ a backend, $\Pi\in\{\mathrm{P1},\mathrm{P2},\mathrm{P3}\}$ and
$o^\star$ a single target. Then

$$
\mathrm{ECVP}(P,b,\Pi,o^\star,\infty)\ \Longleftrightarrow\ \mathrm{ECVP}(P,b,\Pi,o^\star,4),
$$

and the witnessing snapshot may be taken with $\operatorname{depth}(F_0^\ast)\le D_{\rm sel}(P)+2$ and
$|I^\ast|\le 2D_{\rm sel}(P)+5+|M_Q|$. The constant $4$ is tight: each of
$k\in\{0,1,2,3,4\}$ is attained by a nonempty class of Table 6.A, so no smaller constant has the
displayed equivalence.

*Proof.* ($\Leftarrow$) Immediate, since $\mathrm{Runs}^{\le4}_b\subseteq\mathrm{Runs}^{\le\infty}_b$.

($\Rightarrow$) Let $(F_0,\tau)$ witness $\neg\Pi@o^\star$. Lemma E1 produces $(F_0^\ast,\tau_1)$ with
$|\tau_1|\le|\tau|$, the stated depth and cardinality bounds, and the same violated disjunct. Lemma E2
produces $(F_0^\ast,\tau^\ast)$ with $|\tau^\ast|\le4$ and the same violated disjunct. The snapshot
is admissible throughout by $\mathbf{(H1)}$–$\mathbf{(H3)}$ and the plan is witness-preserving by
$\mathbf{(H4)}$–$\mathbf{(H5)}$. Hence $\mathrm{ECVP}(P,b,\Pi,o^\star,4)$.

(Tightness.) Each row of Table 6.A is realized by an explicit $(P,F_0^\ast,Q_b,\tau)$ in the model:
K1a by a policy with $o^\star\in L(D_R)$ and a plan emitting no corresponding guard; K2 by
Definition 3.13 with one frontier member unguarded, whose necessity is Corollary 3.15's first claim;
K3a by adding the restoration premise, whose necessity for P3 is that after two steps the location
bit is false and base §4's P3 condition has a false antecedent, so no violation is recorded; K4a and
K4b by adding the shape role, whose necessity is that \textsc{Sy} requires a $\mathrm{Slot}$ and
\textsc{Cr} requires an existing parent. For each class, the lower bound argument is that *no* trace
of length $k-1$ realizes it: by (6.1) a shorter trace must drop a role, and each of the four roles is
a necessary condition of the corresponding class's final step by the premises of the rules in §2.4.
$\square$

**Corollary 6.7 (P2 horizon).** For cross-backend equivalence, a single-target difference witness
exists at length $\le4$ whenever one exists at all, since Lemmas E1 and E2 apply to each side
separately and the bound is the maximum of two bounds each $\le4$. Base §4's caveat survives
unchanged: "equality at that horizon alone cannot establish equality at each smaller bound", so a
*negative* search result at $k=4$ certifies the absence of a single-target difference but not the
agreement of the two reachable sets at every smaller $k$.

**Corollary 6.8 (relation to T1).** T1 bounds a realizing run by $N_{\mathrm q}-1$ for a quotient
with $N_{\mathrm q}$ reachable states, with $N_{\mathrm q}$ unbounded in general. Theorem T2 supplies,
for the single-target fragment and under $\mathbf{(H1)}$–$\mathbf{(H5)}$, a concrete quotient —
$\varsigma$ of Definition 6.5 — whose reachable portion along a minimal trace has at most five
states, so T1's hypothesis "a quotient satisfying L2 has $N_{\mathrm q}\ge1$ reachable states" is
instantiated with $N_{\mathrm q}\le5$ and T1's bound reproduces $k^\star=4$. T2 is therefore not an
alternative to T1 but a discharge of its hypotheses for a specific fragment.

### 6.7 Tightness and the two quantifier orders

| | Fixed $F_0$ (base §5.3) | Existential $(F_0,\tau)$ (Theorem T2) |
| --- | --- | --- |
| Logical form | $(\mathrm{Fix})$ of §6.1 | $(\mathrm{Exi})$ of §6.1 |
| Universal constant $k^\star$ | **none exists**; the chain family `Glob(/**/leaf)` with a depth-$n$ directory chain needs $n$ steps for a positive depth observation | **$k^\star=4$**, tight |
| Generic bound available | $N_{\mathrm q}-1$ via T1, with $N_{\mathrm q}$ the reachable quotient cardinality and no syntactic bound on it | $4$, with $\varsigma$ as the quotient and $N_{\mathrm q}\le5$ |
| Depth of the witnessing snapshot | unbounded; base §5.1 shows $d(e)=\infty$ for subpaths and recursive globs | $\le D_{\rm sel}(P)+2$ |
| Node count of the witnessing snapshot | unbounded | $\le 2D_{\rm sel}(P)+5+\lvert M_Q\rvert$ |
| What a negative search at the bound proves | nothing beyond the searched set | no single-target violation exists, under $\mathbf{(H1)}$–$\mathbf{(H5)}$ and the $\mathbf{(A\text{-}\cdot)}$ assumptions |
| $k=0$ attained by | — | K0, setup-time persistent write |
| $k=1$ attained by | — | K1a–K1f |
| $k=2$ attained by | — | K2 |
| $k=3$ attained by | — | K3a, K3b |
| $k=4$ attained by | — | K4a, K4b |
| Load-bearing hypothesis | — | $\mathbf{(H1)}$ reachability closure; fails for a pristine-fixture $\mathrm{Adm}$ (Remark 6.3) |

The two rows that make the contrast precise are the first and the last. Base §5.3's construction is
not refuted; it is *relocated*. Under a fixed $F_0$ the trace must build the deep configuration one
level per step, and base's elementary tree-construction argument gives a matching lower bound of
$n$. Under $(\mathrm{Exi})$ the same configuration is chosen as part of $F_0^\ast$, and Lemma E1
bounds how deep it ever needs to be by $D_{\rm sel}(P)+2$ — a quantity computed from the policy's
*syntax* through the residual automaton of base §5.2. The whole gain comes from $\mathbf{(H1)}$ and
$\mathbf{(H3)}$, and §8 records what is lost when they do not hold.

---

## 7. Soundness proofs for the defensive hardening invariants N1–N8

Section 6 bounds the cost of *finding* a single-target violation. This section proves that for a
plan accepted by the defensive normalization passes of `docs/audit-catalog.md` §4.2 there is nothing
to find — at any length, not merely at length four. The three proof rules of base §4 each ask for an
inductive invariant and leave the invariant unsupplied; §§2–5 supply the operational relations such
an invariant must be preserved by; this section supplies the invariants $I_{\rm SBPL}$,
$I_{\rm bwrap}$ and $I_{\rm Landlock}$ and discharges base §4's three clauses for each backend.

Nothing below uses $k^\star=4$. The two results are logically independent and §7.7 says exactly how
they compose.

### 7.1 The proof-rule schema, instantiated

**Definition 7.1 (soundness invariant).** Fix $P$, a backend $b$, $F_0\in\mathrm{Adm}$, a prepared
program $Q_b=C_b(P,F_0,\theta)$ and the prepared initial state $s^0_b=(F_0,\eta_0)$ of base §3.3. A
predicate $I_b$ on machine states is a *soundness invariant* for $(P,b,F_0)$ when

* $\mathbf{(V0)}$ **Base.** $s^0_b\models I_b$.
* $\mathbf{(V1)}$ **Step preservation.** For every transition $s\xrightarrow{a/o}s'$ of §2.4 with
  $s\models I_b$, also $s'\models I_b$ — for all three outcomes $o\in\{\mathrm{ok}(e),
  \mathrm{denied},\mathrm{error}(\epsilon)\}$.
* $\mathbf{(V2)}$ **Local authorization.** For every $s\xrightarrow{a/\mathrm{ok}(e)}s'$ with
  $s\models I_b$: $R_e\cap D^r_P=\varnothing$ and $W_e\cap D^w_P=\varnothing$. The strengthened form
  $\mathbf{(V2^+)}$ replaces the conclusion by $\mathrm{Permit}_P(e)$.
* $\mathbf{(V3)}$ **Teardown.** For every $s\models I_b$ admitting normal termination and every
  $h\in H_P$: $v(\mathrm{finish}_b(s),h)\neq\bot\Rightarrow v(\mathrm{finish}_b(s),h)=v(F_0,h)$.

**Remark 7.2 (the two inert branches of $\mathbf{(V1)}$).** By $\mathbf{(A\text{-}atomic)}$ a denied
or failed request leaves $F$ unchanged and may change only $\eta$ — in practice only by a descriptor
allocation. Every invariant constructed below is a predicate of $F$ and of the prepared program
$Q_b$ held in $\eta$; none constrains the open-handle table $\mathrm{ht}$, and $Q_b$ is written only
at preparation. For those two branches $\mathbf{(V1)}$ is therefore immediate and only the
$\mathrm{ok}(e)$ branch carries content, which is why \textsc{Deny} needs no separate treatment in
any of the three proofs.

**Theorem 7.3 (unbounded soundness from an inductive invariant).** If $I_b$ satisfies
$\mathbf{(V0)}$–$\mathbf{(V2)}$ then the explicit-exclusion form of P1 holds for **every** finite
$k\ge0$; with $\mathbf{(V2^+)}$ in place of $\mathbf{(V2)}$, full refinement holds for every finite
$k\ge0$. If $I_b$ additionally satisfies $\mathbf{(V3)}$ then P3 holds for every finite $k\ge0$.

*Proof.* Let $\rho=s_0\xrightarrow{a_1/o_1}s_1\cdots\xrightarrow{a_n/o_n}s_n$ be a run with
$s_0=s^0_b$ and $n\le k$. By $\mathbf{(V0)}$, $s_0\models I_b$; by induction on $j$ using
$\mathbf{(V1)}$, $s_j\models I_b$ for every $j\le n$. Now $\mathrm{Eff}_b(\rho)$ consists exactly of
those $e$ with $o_j=\mathrm{ok}(e)$, and each such $e$ arises from a transition out of $s_{j-1}$,
which satisfies $I_b$; so $\mathbf{(V2)}$ applies at each and gives the two displayed emptiness
conditions, which is P1 for this $\rho$. For $n=0$ the effect word is empty and P1 is vacuous. For
P3, $s_n\models I_b$ and $\mathbf{(V3)}$ gives the host condition at $F_\rho=\mathrm{finish}_b(s_n)$;
the zero-request case is $\mathbf{(V3)}$ at $s^0_b$, which $\mathbf{(V0)}$ supplies. Since $k$ was
arbitrary the conclusion holds at every finite bound. $\square$

Theorem 7.3 is the displayed content of base §4's "**Sufficient proof rule.** … Induction on run
length proves full refinement for every finite bound." Its hypotheses are what §§7.3–7.5 discharge.
Base §4's warning that "P1 alone supplies no such implication without a theorem connecting all
changes visible to the host with the projected effects and the protected set" is the reason
$\mathbf{(V3)}$ is listed separately and is proved separately in each backend below.

**Lemma 7.4 (effect–atom alignment).** For every transition $s\xrightarrow{a/\mathrm{ok}(e)}s'$ of
§2.4:

1. every $q\in R_e$ is the canonical path of some
   $\alpha\in\mathrm{Req}(s,a)$ with $\mathrm{op}(\alpha)\in\{\textsf{rd-data},\textsf{rd-meta}\}$;
2. every $q\in W_e$ is the canonical path of some
   $\alpha\in\mathrm{Req}(s,a)$ with
   $\mathrm{op}(\alpha)\in\{\textsf{wr-data},\textsf{wr-create},\textsf{wr-unlink}\}$.

*Proof.* Row by row from Table 2.A. $\mathtt{open\_read}$: $R_e=\{q\}$ and $\textsf{rd-data}@q$,
$\textsf{rd-meta}@q\in\mathrm{Req}$. $\mathtt{open\_write}$: $W_e=\{q\}$, $\textsf{wr-data}@q$.
$\mathtt{create\_file}$, $\mathtt{mkdir}$, $\mathtt{symlink}$: $W_e=\{q\}$, $\textsf{wr-create}@q$.
$\mathtt{unlink}$: $W_e=\{q\}$, $\textsf{wr-unlink}@q$. $\mathtt{rename}$: $W_e=\{q_1,q_2\}$ with
$\textsf{wr-unlink}@q_1$ and $\textsf{wr-create}@q_2$ both in $\mathrm{Req}$. $\mathtt{link}$:
$R_e=\{q_1\}$ with $\textsf{rd-meta}@q_1$, and $W_e=\{q_2\}$ with $\textsf{wr-create}@q_2$.
$\mathtt{fcntl\_op}$: $R_e=W_e=\varnothing$, so both clauses are vacuous. $\square$

Lemma 7.4 is the bridge that makes $\mathbf{(V2)}$ a *local* condition on $\mathrm{dec}_b$: it says
the authorization check of a successful step touches every location the step's observation reports,
with no location reported unchecked. Table 2.A was constructed to make this true, and Proposition
2.10's adequacy claim is its companion in the other direction.

**Definition 7.5 (pointwise denial).** For a canonical path $q$ let $\mathrm{At}^r(q)$ be the set of
atoms with op in $\{\textsf{rd-data},\textsf{rd-meta}\}$ whose context carries canonical path $q$,
over all mounts, identities and kinds, and $\mathrm{At}^w(q)$ likewise for
$\{\textsf{wr-data},\textsf{wr-create},\textsf{wr-unlink}\}$. Put

$$
\mathrm{PD}_b(Q_b,F)\iff
\Bigl(\forall q\in D^r_P\ \forall\alpha\in\mathrm{At}^r(q).\ \mathrm{dec}_b(Q_b,\alpha)=\mathsf{deny}\Bigr)
\wedge
\Bigl(\forall q\in D^w_P\ \forall\alpha\in\mathrm{At}^w(q).\ \mathrm{dec}_b(Q_b,\alpha)=\mathsf{deny}\Bigr).
$$

The second argument is written because $\mathrm{dec}_{\rm Landlock}$ reads $F$ through
$\mathrm{granted}$ (Definition 5.7); for the other two backends $\mathrm{PD}_b$ does not depend on
it.

**Corollary 7.6.** If $s=(F,\eta)\models\mathrm{PD}_b(Q_b,F)$ then every transition out of $s$
satisfies the conclusion of $\mathbf{(V2)}$.

*Proof.* Let $s\xrightarrow{a/\mathrm{ok}(e)}s'$ and suppose $q\in R_e\cap D^r_P$. By Lemma 7.4 some
$\alpha\in\mathrm{At}^r(q)\cap\mathrm{Req}(s,a)$, and by $\mathrm{PD}_b$ that atom is denied, so
\textsc{Auth} fails and \textsc{Deny} fires — contradicting $o=\mathrm{ok}(e)$. The write conjunct is
identical with $\mathrm{At}^w$. $\square$

Corollary 7.6 reduces $\mathbf{(V2)}$ to a statement about $\mathrm{dec}_b$ and leaves
$\mathbf{(V1)}$ and $\mathbf{(V3)}$ as the genuinely inductive obligations. The three backends differ
in exactly one structural respect, recorded next, and that difference is what decides how hard each
of the three proofs is.

**Table 7.A. What each decision function reads, and the resulting invariant shape.**

| Backend | $\mathrm{dec}_b$ reads | Mutable during a run? | Shape of $I_b$ |
| --- | --- | --- | --- |
| SBPL | $Q$ and the atom's own $\langle q,m,i,\kappa,\mathit{cmd}\rangle$ | $Q$ immutable; $\kappa$ and $q$ supplied per request | $\mathrm{PD}$ static; invariant carries only the P3 rigidity clauses |
| bwrap | $M$ through $\mathrm{vis}$, $\mathrm{rw}$ at the atom's $q$ (Definition 4.9) | $M$ written only by $\mathrm{eval\_setup}$ (Lemma 4.13) | $\mathrm{PD}$ static; invariant is a property of the plan |
| Landlock | $\mathcal H$, $J$ **and** $\mathrm{Anc}(F,\cdot)$ (Definitions 5.7, 5.8) | $J$ immutable (Lemma 5.9) but $\mathrm{granted}$ is not (Lemma 5.10) | $\mathrm{PD}$ genuinely dynamic; invariant must bound $\mathrm{granted}$ |

### 7.2 The hardening passes as policy transformers

**Definition 7.7 (hardening transformer).** Write $\mathcal T_b$ for the backend's normalization
pass, taking a prepared program $Q_b$ and a *protected selector family* $\mathcal S$ to either a
hardened program $\mathcal T_b(Q_b,\mathcal S)$ together with a diagnostic record, or a **rejection**
— a record carrying at least one `error`-severity diagnostic, which the installation contract of
`docs/audit-catalog.md` §4.1 forbids installing. Every theorem of §§7.3–7.5 is conditioned on
acceptance: a rejected plan asserts nothing and protects nothing. The passes are
`harden_sbpl`, `harden_bwrap` and `harden_landlock`
(`src/sandbox_verify/harden/sbpl_hardener.py:249–296`,
`src/sandbox_verify/harden/bwrap_hardener.py:334–373`,
`src/sandbox_verify/harden/landlock_hardener.py:190–223`), and the per-pass configuration flags
named below are the fields of `HardeningConfig`
(`src/sandbox_verify/harden/diagnostics.py:41–50`).

**Table 7.B. The transformations, the catalog invariant each realizes, and the operational
condition it establishes.**

| Transformation | Flag | Invariant | Operational condition established | Table 6.A class closed |
| --- | --- | --- | --- | --- |
| H-SBPL-1 · canonical deny-last stratification | `enforce_deny_last` | N5 | (S1) and (S2) of Definition 3.8, hence Proposition 3.9 | K1b |
| H-SBPL-2 · brace-expanded, wildcard-intermediate ancestor unlink pinning | `expand_brace_ancestors`, `pin_glob_intermediates` | N2 | ancestor-completeness, Definition 3.13, hence Theorem 3.14 | K2, K3a, K4a, K4b |
| H-SBPL-3 · missing-target creation guards and declared read denials | `guard_nonexistent_targets` | N4 | $\textsf{wr-create}$, $\textsf{wr-data}$, $\textsf{wr-unlink}$ denied at the target for *every* kind, $\mathrm{Slot}$ included; $\textsf{file-read*}$ denied at every read-tagged target, discharging $\mathbf{(C\text{-}read)}$ for the declared selectors | K1a (declared read selectors), K1e, K3b |
| H-SBPL-4 · `fcntl` command guards | `block_fcntl_commands` | N7 | command coverage, Definition 3.16, via Lemma 3.17 | K1f |
| H-SBPL-6 · additive repair of double-escaped raw-regex deny literals | — | N1 | every positive $\mathrm{Regex}$ literal of a non-`default` $\mathsf{deny}$ clause is accompanied by a clause whose `#"..."` surface denotes the single-escaped pattern of §3.3, so a declared $D^r_P$ or $D^w_P$ target survives the escaping layer; $\mathrm{RequireNot}$ subformulas and every $\mathsf{allow}$ clause are copied verbatim | K1a, and the K1b-shaped residue of an inert deny |
| H-SBPL-5 · normalization certificate | — | N1 | round trip, grant preservation, fallback preservation, fixed point, over every clause above | — |
| H-BWRAP-1 · stratified read-only mount overlays | — | N5 | the sort hypothesis of Proposition 4.7; no writable exception revived under a read-only parent | — |
| H-BWRAP-2 · read-only restriction of covering mounts | `enforce_ro_masks` | N6 | $\mathrm{rw}(M,q)=\mathsf{ro}$ at and below every protected target, hence Lemma 4.8 | K1d, K3b |
| H-BWRAP-3 · refusal of missing-allow parent widening | `forbid_missing_allow_widening` | N4 | boundary (B3): the widened plan of Lemma 4.12 is rejected, never emitted | K1e |
| H-BWRAP-4 · depth-complete, empty-directory-inclusive coverage | `protect_empty_dirs` | N3, N6 | boundaries (B1), (B2): an incomplete enumeration or a non-identity-mapped source is rejected | K1c, K1e |
| H-BWRAP-5 · plan certificate | — | N6 | argv round trip, no writable mount introduced, fixed point | — |
| H-LL-1 · ABI-monotonic `handled_access_fs` with forced `REFER` | `enforce_landlock_refer` | N8 | $\mathcal H\subseteq\mathcal A_\alpha$, every grant $\subseteq\mathcal H$, and $\texttt{REFER}\in\mathcal H$ at $\alpha\ge2$, the hypothesis of Theorem 5.15 | K2 at $\alpha=1$ |
| H-LL-2 · missing-target ancestor tightening | `guard_nonexistent_targets` | N4 | $\mathcal C_{\rm mk}=\{\texttt{MAKE\_REG},\texttt{MAKE\_DIR},\texttt{MAKE\_SYM}\}$ removed from every covering directory grant, $\mathcal W_\alpha$ from every grant covering or covered by a protected path | K1e |
| H-LL-3 · unsafe-symlink rejection | — | N4 | $\mathrm{dom}(J)$ restricted to objects whose resolution path the workload cannot alter | K3b |

The H-SBPL-6 row's last column needs one word of care. A doubly escaped deny does not fail (S2);
it fails to match at all. The escape it leaves open is therefore K1a at a read target and, where a
covering allow is present, a K1b-*shaped* outcome reached through an inert deny rather than through
a mis-ordered one. H-SBPL-1 cannot close that residue, because stratifying a clause whose language
is not the intended one changes nothing; §3.3's reading of the `#"..."` surface is what identifies
it. The row's invariant column is the pass's own classification
(`src/sandbox_verify/harden/sbpl_hardener.py:230–231`): a mis-denoting literal is an N1 obligation —
an emitted artifact must denote what its surface says — and not an N5 ordering one.

A hardener that tightened by discarding the policy would satisfy every soundness claim vacuously.
The complementary property is therefore part of the contract and is proved first.

**Proposition 7.8 (every pass is a restriction).** Let $Q'_b=\mathcal T_b(Q_b,\mathcal S)$ be
accepted. Then for every atom $\alpha$ (and, for Landlock, every $F$),

$$
\mathrm{dec}_b(Q'_b,\alpha)=\mathsf{allow}\ \Longrightarrow\ \mathrm{dec}_b(Q_b,\alpha)=\mathsf{allow}.
$$

*Proof.* **SBPL.** $\mathcal T_{\rm SBPL}$ is the composition of a stable reordering by the key
$\mathsf{default}\mapsto0$, $\mathsf{allow}\mapsto1$, $\mathsf{deny}\mapsto2$ with the appending of
deny rules. Assume the side condition $\mathbf{(S0)}$ that a `default` form denotes the fallback
$\delta_0$ of Definitions 3.6–3.7 rather than a member of $\mathrm{Match}$; the pass enforces it
syntactically by rejecting any output with $\delta_0$ changed. Reordering leaves the multiset of
rules, hence the set of *matching rules*, unchanged. If the reordered profile allows $\alpha$ then by
(S1) no matching rule is a deny, so every matching rule is an allow, so the last match in the
original order is an allow and $Q$ allows $\alpha$ too; if $\mathrm{Match}=\varnothing$ both return
$\delta_0$. Appending a deny can only move a decision from $\mathsf{allow}$ to $\mathsf{deny}$,
because under $\mathrm{eval}^{\rm ord}$ an appended rule either does not match, or matches and
becomes the maximum index. The pass additionally asserts equality of the allow multiset and of
$\delta_0$ and rejects otherwise (`src/sandbox_verify/harden/sbpl_hardener.py:285–288`).
H-SBPL-6 is an instance of the appending half and of nothing else. For a rule it repairs, the
generator **retains** that rule and emits the repaired clause beside it (`ibid.:128–151`); no rule
is ever rewritten in place. Additivity is forced rather than chosen: by §3.3 the surfaces `#"\\."`
and `#"\."` denote incomparable languages, so a repaired clause is in general neither a widening nor
a narrowing of the clause it repairs and *substitution* would not be a restriction, whereas
*addition* is one by the argument just given — $\mathrm{Match}$ gains deny indices only, the allow
multiset is untouched, and the equality asserted at `ibid.:285–288` still holds. Two syntactic
guards keep the emission inside the deny stratum. The generator skips every rule whose action is not
$\mathsf{deny}$ and every rule mentioning `default` (`ibid.:134–136`), so no grant is copied and no
carrier of $\delta_0$ is disturbed, which is what leaves $\mathbf{(S0)}$ intact. The repair descends
through $\mathrm{RequireAll}$ and $\mathrm{RequireAny}$ but returns a $\mathrm{RequireNot}$ node
verbatim (`ibid.:92–101`), so an author's carve-out is reproduced, not moved. The second guard is
not needed for the restriction claim — appending any deny preserves it — but it is needed for the
dual claim: since $\mathrm{Sat}_\pi(\mathrm{RequireNot}(\phi),\alpha)\iff
\neg\mathrm{Sat}_\pi(\phi,\alpha)$, a rule
$(\mathsf{deny},\mathrm{ops},[\mathrm{RequireNot}(\phi_1)],-)$ taken together with a repair
$(\mathsf{deny},\mathrm{ops},[\mathrm{RequireNot}(\phi_2)],-)$ denies
$X\setminus\bigl(L(\phi_1)\cap L(\phi_2)\bigr)$, which for disjoint $L(\phi_1),L(\phi_2)$ — the
generic case of a double-escape repair, by §3.3 — is the *unconditioned* deny on $\mathrm{ops}$.
Repairing under a negation would thus erase an explicit exclusion and cost permitted behaviour in
the sense of Proposition 7.29.
**bwrap.** $\mathcal T_{\rm bwrap}$ rewrites $\mathsf{bind}\mapsto\mathsf{roBind}$ and seals a
$\mathsf{tmpfs}$ with $\mathsf{remountRo}$, appends $\mathsf{roBind}$ overlays, and reorders; it never
emits a writable record that was absent, and the pass asserts
$\mathrm{writes}(Q')\subseteq\mathrm{writes}(Q)$ as a multiset and rejects otherwise
(`src/sandbox_verify/harden/bwrap_hardener.py:364–368`). By Definition 4.9 a decision depends on $M$ only through
$\mathrm{vis}$ and $\mathrm{rw}$, and both are monotone: $\mathrm{rw}$ can only fall from
$\mathsf{rw}$ to $\mathsf{ro}$, and a grown $\mathrm{vis}$ is accompanied by
$\mathrm{rw}=\mathsf{ro}$ at the new location, since the only appended records are
$\mathsf{roBind}$ overlays and $\mathsf{remountRo}$ seals. Hence no *write* atom newly becomes
$\mathsf{allow}$. For *read* atoms the statement needs one side condition and is false without it:
an appended $\mathsf{roBind}$ whose destination no earlier record covers does enlarge
$\mathrm{vis}$, and by Definition 4.9 a read atom there moves from $\mathsf{deny}$ to
$\mathsf{allow}$. The pass emits such overlays only at members of $\mathcal S$ whose host lookup
already succeeded (`src/sandbox_verify/harden/bwrap_hardener.py:309–313`), so the enlargement is
confined to $L(\mathcal S)$ and the condition is

$$
\mathbf{(C\text{-}disj)}\qquad L(\mathrm{br}(\mathcal S))\cap D^r_P=\varnothing,
$$

read as: the protected family names *write*-protection targets, not read-exclusion targets. A path
that is both read-denied and write-protected must be withheld from $\mathcal S$ and masked instead,
by $\mathbf{(M2)}$ of Definition 7.16. $\mathbf{(C\text{-}disj)}$ is checkable where $\mathcal S$
is built and nowhere else, and §8.3 records it with the other side conditions.
**Landlock.** Lemma 7.21 below. $\square$

The SBPL and bwrap halves of Proposition 7.8 are the formal readings of two assertions the passes
make about their own output; the Landlock half is not an assertion but a lattice computation, and it
is the one place where enlarging the *handled* set could in principle enlarge an *effective* grant.

### 7.3 $I_{\rm SBPL}$: ancestor-complete pinning is inductive

**Definition 7.9 (protected family, branches and prefix predicates).** A protected selector family
$\mathcal S$ is a finite set of selectors each tagged $\mathsf{literal}$, $\mathsf{subpath}$ or
$\mathsf{glob}$. Brace expansion $\mathrm{br}(\cdot)$ replaces each innermost choice
$\{v_1,\ldots,v_t\}$, $t\ge2$, by its $t$ substitutions and iterates, so that

$$
L(e)=\bigcup_{e'\in\mathrm{br}(e)}L(e'),\qquad
\mathrm{br}(e)\ \text{brace-free and finite.}
$$

For a brace-free branch $e'$ with components $c_1\cdots c_m$ let $\mathrm{reg}_j(e')$ be the
concatenation of the component translations of $c_1,\ldots,c_j$ — a literal component contributing
itself, `*` contributing `[^/]*`, `?` contributing `[^/]`, a character class contributing a
separator-free class, and a whole-component `**` contributing `(/[^/]+)*` —
and let $L_j(e')$ be its language, read as the singleton $\{c_1\cdots c_j\}$ while no
metacharacter has yet occurred. This is `branches` and `_component`
(`src/sandbox_verify/harden/diagnostics.py:112–192`); whole-component occupancy of `**` and the
separator-freedom of classes are checked there rather than assumed.

**Lemma 7.10 (prefix coverage).** Let $e'$ be a brace-free branch with components $c_1\cdots c_m$
and let $o\in L(e')=L_m(e')$. Then every nonempty prefix $x\preceq o$ lies in $L_j(e')$ for some
$j\le m$.

*Proof.* Since $\mathrm{reg}_m$ is the concatenation of the $m$ component translations, a match of
$o$ factors as $o=u_1u_2\cdots u_m$ where $u_j$ is the block consumed by $c_j$. A non-`**` component
consumes exactly one component, because every atom of its translation is separator-free; a `**`
consumes $t_j\ge0$ components. Put $\ell_j=|u_1\cdots u_j|$, so $0=\ell_0\le\ell_1\le\cdots\le
\ell_m=|o|$, and note $u_1\cdots u_j\in L_j(e')$ for each $j$ since the first $j$ translations match
that prefix. Let $x\preceq o$ be nonempty with $|x|=\ell$, $1\le\ell\le|o|$, and let $j$ be least
with $\ell_j\ge\ell$. If $c_j\neq\mathtt{**}$ then $\ell_j=\ell_{j-1}+1$ and minimality forces
$\ell=\ell_j$, so $x=u_1\cdots u_j\in L_j(e')$. If $c_j=\mathtt{**}$ then
$\ell_{j-1}<\ell\le\ell_j$; truncating $u_j$ to its first $\ell-\ell_{j-1}$ components leaves a word
still matched by `(/[^/]+)*`, so $x\in L_j(e')$ as well. $\square$

**Lemma 7.11 (H-SBPL-2 and H-SBPL-3 give ancestor-completeness).** Let $\mathcal T_{\rm SBPL}$ be
applied to $\mathcal S$ with `expand_brace_ancestors` and `pin_glob_intermediates` enabled and
`guard_nonexistent_targets` enabled, and let $Q'$ be the accepted output. Then $Q'$ is
ancestor-complete, in the sense of Definition 3.13, for
$\mathcal O=L(\mathrm{br}(\mathcal S))$.

*Proof.* Fix $o\in\mathcal O$ and a branch $e'\in\mathrm{br}(\mathcal S)$ with $o\in L(e')$, say with
components $c_1\cdots c_m$. Recall from §0 that $\mathrm{Front}(F,o)$ depends only on the word $o$,
so it is the chain of the $|o|$ nonempty prefixes of $o$ in every state.

Let $x\in\mathrm{Front}(F,o)$ with $x\neq o$. By Lemma 7.10, $x\in L_j(e')$ for some $j\le m$.
*Case $j<m$.* The pass emits, for every prefix index $j<m$, the rule
$(\mathsf{deny},\{\textsf{file-write-unlink}\},[\mathrm{RequireAll}(\mathrm{VnodeType}(\mathrm{dir}),
\varphi_j)],-)$ with $\varphi_j=\mathrm{Literal}(c_1\cdots c_j)$ when $\mathrm{reg}_j$ is still
metacharacter-free and $\varphi_j=\mathrm{Regex}(\rho_j)$, with $\rho_j$ the both-ends-anchored form
of $\mathrm{reg}_j$, otherwise
(`src/sandbox_verify/harden/sbpl_hardener.py:167–174`); the two flags are exactly the two guards that would otherwise skip the
brace-expanded and the metacharacter-carrying prefixes. By §3.3,
$\mathrm{Sat}_\pi(\varphi_j,\alpha)$ holds for the atom
$(\textsf{wr-unlink},\langle x,\cdot,\cdot,\mathrm{dir},\cdot\rangle)$, since $\mathrm{Sat}$ is
evaluated on the canonical path and $x\in L_j(e')$, and
$\mathrm{Sat}_\pi(\mathrm{VnodeType}(\mathrm{dir}),\alpha)$ holds because $x$ is a proper prefix of a
path that resolves, hence a directory. The rule lies in the deny stratum, so by Proposition 3.9 both
evaluation conventions return $\mathsf{deny}$: $Q'$ unlink-guards $x$ for kind $\mathrm{dir}$.
*Case $j=m$.* Then $x\in L(e')$, so $x$ is covered by the target guard of the next paragraph, whose
denial includes $\textsf{file-write-unlink}$ at every kind.

For $o$ itself the pass emits
$(\mathsf{deny},\{\textsf{file-write-create},\textsf{file-write-data},\textsf{file-write-unlink}\},
[\varphi_m],-)$ with $\varphi_m$ a $\mathrm{Literal}$, a $\mathrm{Subpath}$ or a
$\mathrm{Regex}$ according to the branch kind (`src/sandbox_verify/harden/sbpl_hardener.py:175–184`), carrying **no**
$\mathrm{VnodeType}$ conjunct, so it fires at every kind including the kind of a $\mathrm{Slot}$
target. Hence $Q'$ unlink-guards $o$ for kind $K(i_o)$, and also denies $\textsf{wr-create}@o$ and
$\textsf{wr-data}@o$. For a $\mathsf{subpath}$ branch, $L(\mathrm{Subpath}(x))={\downarrow}x$ by
Lemma 3.4, so the single target guard also covers every intermediate directory *inside* the
protected subtree, which the prefix family does not reach. $\square$

**Definition 7.12 (the SBPL invariant).** With $\mathcal O=L(\mathrm{br}(\mathcal S))$ put

$$
I_{\rm SBPL}(F,\eta)\iff
\underbrace{\forall o\in\mathcal O.\ E\!\restriction_{\mathrm{Front}(F_0,o)}
 = E_0\!\restriction_{\mathrm{Front}(F_0,o)}}_{\text{(R) frontier rigidity}}
\ \wedge\
\underbrace{\forall o\in\mathcal O\cap H_P.\ v(F,o)=v(F_0,o)}_{\text{(P) value preservation}},
$$

where $E\!\restriction_{Y}$ abbreviates the restriction of the directory map to the entries binding
the members of $Y$.

**Theorem 7.13 (SBPL unbounded soundness).** Assume

* $\mathbf{(C\text{-}cover)}$ $D^w_P\cup H_P\subseteq\mathcal O$;
* $\mathbf{(C\text{-}read)}$ $D^r_P\subseteq\bigcup\{\,L(\varphi_j)\ :\ j>\jmath,\
  \textsf{file-read*}\in{\uparrow}\mathrm{ops}(r_j)\,\}$ — a read-denial clause covering the
  explicit read-exclusion set lies in the deny stratum, where H-SBPL-1 places it. The pass
  discharges this premise itself, rather than assuming it of the input profile, for every selector
  handed to it as `protected_read_paths` or `protected_read_patterns`
  (`src/sandbox_verify/harden/sbpl_hardener.py:255–256`): such a selector is tagged and run through
  the same brace expansion and prefix construction as a write-protected one (`ibid.:160–164`), and
  H-SBPL-3 emits $(\mathsf{deny},\{\textsf{file-read*}\},[\varphi_m],-)$ at its target beside the
  write guards (`ibid.:180–181`), so $L(\mathrm{br}(\cdot))$ of its branches is contained in the
  right-hand side. The assumption is load-bearing only for read exclusions the caller leaves
  undeclared;
* $\mathbf{(C0)}$ neither $\mathrm{eval\_setup}$ nor $\mathrm{finish}_{\rm SBPL}$ writes at any
  $h\in H_P$;
* $\mathbf{(S0)}$ of Proposition 7.8, and the hypotheses of Lemma 7.11.

Let $Q'$ be the accepted output of $\mathcal T_{\rm SBPL}$. Then $I_{\rm SBPL}$ is a soundness
invariant for $(P,\mathrm{SBPL},F_0)$, and therefore P1 and P3 hold at **every** finite $k\ge0$.

*Proof.* $\mathbf{(V0)}$: at $s^0_{\rm SBPL}=(F_0,\eta_0)$ both conjuncts are identities.

$\mathbf{(V2)}$: we verify $\mathrm{PD}_{\rm SBPL}(Q')$ and apply Corollary 7.6. For $q\in D^w_P$:
by $\mathbf{(C\text{-}cover)}$, $q\in\mathcal O$, so by Lemma 7.11 the target guard denies all three
write tokens at $q$ at every kind; by Definition 3.3 the write atoms $\textsf{wr-data}$,
$\textsf{wr-create}$, $\textsf{wr-unlink}$ map to exactly those three tokens, and by Proposition 3.9
the deny stratum decides. For $q\in D^r_P$: by $\mathbf{(C\text{-}read)}$ some deny rule in the
stratum $(\jmath,n]$ matches the read atom, and Proposition 3.9 again returns $\mathsf{deny}$ under
both conventions. Note $\mathrm{PD}_{\rm SBPL}$ is free of $F$: $\mathrm{dec}_{\rm SBPL}$ reads only
$Q'$ and the atom's own context, and $Q'$ is immutable.

$\mathbf{(V1)}$: by Remark 7.2 only the $\mathrm{ok}(e)$ branch needs work. *(R).* By Lemma 7.11 and
$\mathbf{(C\text{-}cover)}$, $Q'$ is ancestor-complete for $\mathcal O$, and ancestor-completeness is
a condition on $Q'$ and the *word* $o$ alone, so it holds at every state without re-proof. Theorem
3.14 applies at $s$ and gives that the entries along $\mathrm{Front}(F,o)=\mathrm{Front}(F_0,o)$
agree in $F'$ with those in $F$; composing with the induction hypothesis $E\!\restriction=
E_0\!\restriction$ gives (R) at $s'$. *(P).* Let $o\in\mathcal O\cap H_P$ and suppose
$v(F',o)\neq v(F,o)$. The host observation of base §4 is a function of the kind, contents and
selected metadata at $o$, so some rule must have changed $K$, $B$ or the entry at $o$. By inspection
of §2.4 the only successful rules changing $B(i)$ are \textsc{OWr}, which requires
$\textsf{wr-data}@o$; the only rules changing the entry at $o$ are \textsc{Cr}, \textsc{Mk},
\textsc{Sy}, \textsc{Ln} (requiring $\textsf{wr-create}@o$), \textsc{Un} (requiring
$\textsf{wr-unlink}@o$) and \textsc{Rn} (requiring $\textsf{wr-unlink}@o$ as source or
$\textsf{wr-create}@o$ as target); and no rule changes $K$ or $S$ of an existing object. All of
those atoms are denied at $o$ by the target guard, so \textsc{Deny} fires and $F'=F$, contradicting
the assumption. Hence (P) is preserved.

$\mathbf{(V3)}$: for the SBPL backend $\mathrm{finish}_{\rm SBPL}$ performs no namespace teardown, so
by $\mathbf{(C0)}$ $v(\mathrm{finish}_{\rm SBPL}(s),h)=v(F,h)$ for $h\in H_P$, and (P) together with
$\mathbf{(C\text{-}cover)}$ gives $v(F,h)=v(F_0,h)$, which is P3's conclusion — in the stronger form
that drops the antecedent, hence also protecting against deletion.

Theorem 7.3 now yields P1 and P3 at every finite $k$. $\square$

**H-SBPL-6 preserves $I_{\rm SBPL}$, and the proof above needs no amendment.** Every denial the
proof consumes is supplied by Lemma 7.11 from the H-SBPL-2 and H-SBPL-3 guards, whose predicates the
pass builds from $\mathrm{br}(\mathcal S)$ and never from the input profile's text; H-SBPL-6's
clauses come from the profile instead, and they are *added*. Adding deny clauses disturbs neither
conjunct of Definition 7.12: if $Q'$ is ancestor-complete for $\mathcal O$ in the sense of
Definition 3.13 and $Q''$ extends $Q'$ by deny rules appended after $\jmath$, then $Q''$ is
ancestor-complete for $\mathcal O$ as well, because Definition 3.13 asks for denials and
Proposition 3.9 keeps any matching member of $(\jmath,n]$ decisive. Hypothesis (S1) survives because
the additions are denies appended last
(`src/sandbox_verify/harden/sbpl_hardener.py:236`); hypothesis (S2) survives because H-SBPL-6 copies
$\mathrm{ops}(r_j)$ verbatim, leaving $\bigcup_{j>\jmath}\mathrm{ops}(r_j)$ unchanged, so the
emission introduces no covering token coarser than the clause it repairs and inherits exactly the
specificity obligation H-SBPL-1 already discharges for $r_j$. Hence $\mathbf{(V1)}$ and
$\mathbf{(V2)}$ hold of $Q''$ whenever they hold of $Q'$, by Proposition 7.8 in the only direction
used here: a decision can move from $\mathsf{allow}$ to $\mathsf{deny}$ and not back. What H-SBPL-6
changes is not the proof but the reach of its premises. A profile whose read-denial clause is doubly
escaped does not satisfy $\mathbf{(C\text{-}read)}$ at all, however its text reads, since by §3.3
that clause's language is disjoint from the one its surface suggests; the repaired copy is what
makes the premise true of the accepted output.

**Fixed-point idempotence under H-SBPL-6.** H-SBPL-5's assertion
(`src/sandbox_verify/harden/sbpl_hardener.py:293–294`) quantifies over the whole emission, H-SBPL-6
included. Re-running the pass on its own output re-derives each repaired clause, and the duplicate
filter — seeded with the rendering of every rule already present (`ibid.:217–221`) — discards it, so
the artifact is stable. That is a fixed point exactly when the repair is *repair-stable*: when the
double-escape substitution (`ibid.:23`) composed with itself agrees with itself on the pattern at
hand. It is repair-stable at one level of double-escaping and fails at two or more, where a surface
carrying four backslashes before a metacharacter repairs to three and then again to two. Such an
input is for that reason never *accepted*: the fixed-point assertion fires and the call yields no
plan — it raises rather than returning a record carrying an `error`-severity diagnostic, so a caller
must read the exception as the rejection of Definition 7.7. Every theorem of §§7.3–7.5 is
conditioned on acceptance, so the soundness statements are untouched, and the residue is a limit on
*completeness of repair*, not on soundness.

**Corollary 7.14 (the conclusion does not depend on $\mathbf{(A\text{-}order)}$).** Every use of an
evaluation convention in the proof of Theorem 7.13 is through Proposition 3.9, whose hypothesis
H-SBPL-1 establishes. Hence the conclusion holds verbatim under
$\mathrm{dec}_{\rm SBPL}=\mathrm{eval}^{\rm spec}_{\rm SBPL}$, and the kernel conflict-resolution
rule — which `docs/audit-catalog.md` §3 declines to fix on representational evidence — is not a
hypothesis of the soundness result. It *is* a hypothesis of Theorem T2, and §8 records the
asymmetry.

**Corollary 7.15 (descriptor coverage).** If additionally $S^\star\subseteq S$ for the command set
$S$ of the H-SBPL-4 clause, then no run of any length produces a successful
$\mathtt{fcntl\_op}(\mathit{fd},\mathit{cmd})$ with $\mathit{cmd}\in S^\star$, and the third disjunct
of $\neg\mathrm{P1}@o^\star$ (Definition 6.1) is unrealizable for those commands.

*Proof.* Lemma 3.17 gives command coverage; \textsc{Fc} requires $\textsf{fcntl}@q$ with the command
in context, which is then denied. $\square$

### 7.4 $I_{\rm bwrap}$: the invariant is a property of the plan

Because $M$ is written only by $\mathrm{eval\_setup}$ (the structural reason recorded after Lemma
4.13) and $\mathrm{mount\_of}(M,\cdot)$ is keyed on the canonical path, the bwrap invariant carries no
dynamic authorization content at all. What remains is to say which plan conditions the passes
establish, and to prove that the reordering of H-BWRAP-1 preserves them.

**Definition 7.16 (plan conditions).** A prepared plan $Q_{\rm bwrap}=([m_1,\ldots,m_n],\Pi,
\mathrm{Syn})$ with mount table $M=\mathrm{eval\_setup}(M_0,[m_1,\ldots,m_n])$ satisfies

* $\mathbf{(M1)}$ **write masking.** $\forall q\in D^w_P\cup H_P$:
  $\mathrm{rw}(M,q)=\mathsf{ro}$ or $\neg\mathrm{vis}(M,q)$;
* $\mathbf{(M2)}$ **read occlusion.** $\forall q\in D^r_P$: $\neg\mathrm{vis}(M,q)$, or
  $\mathrm{mount\_of}(M,q)$ is a plan-owned substitute ($\mathrm{own}=\mathrm{true}$,
  $\mathrm{root}=\star$ or a masked source);
* $\mathbf{(M3)}$ **frontier immobility.** $\forall o\in\mathcal O\ \forall x\in\mathrm{Front}(F_0,o)$
  with $x\neq o$: $\mathrm{rw}(M,x)=\mathsf{ro}$, or $\mathrm{mount\_of}(M,x)\neq
  \mathrm{mount\_of}(M,y)$ for every $y$ outside ${\downarrow}x$;
* $\mathbf{(M4)}$ **slot occupancy.** every $q\in D^w_P\cup H_P$ whose $F_0$-resolution is a
  $\mathrm{Slot}$ carries a read-only placeholder in $\mathrm{Syn}$.

The union $D^w_P\cup H_P$ is not a redundancy. Base §2.2 derives $D^w_P=L(D_W)\cup L(G)$ and
$H_P=L(H)\cap{\downarrow}W$ independently and states outright that "no assumption requires
$H_P\subseteq L(G)$", so a host-observed location need not be write-excluded. P3's obligation is
therefore not a consequence of P1's, and every clause below that carries P3 must name $H_P$
explicitly. $\mathbf{(C\text{-}cover)}$ was stated over $D^w_P\cup H_P$ for the same reason.

**Lemma 7.17 (H-BWRAP-1 preserves the conditions it reorders).** Let $[m_1,\ldots,m_n]$ satisfy
$\mathbf{(M1)}$–$\mathbf{(M4)}$ and let $[m'_1,\ldots,m'_n]$ be its H-BWRAP-1 reordering — stable, by
the key *(setup before remount, then increasing destination depth, then substitutes after read-only
after temporary after plain)*. Then $[m'_1,\ldots,m'_n]$ satisfies them too, and its mount table is
occlusion-free.

*Proof.* The setup block of the reordered plan is sorted by non-decreasing destination depth, so
Proposition 4.7 applies to it and $\mathrm{live}(M')=M'$ for that block; the trailing
$\mathsf{remountRo}$ records are sorted by *decreasing* depth and each lowers $\mathrm{rw}$ at an
already-covered destination, so they add no occlusion and only shrink $\mathrm{rw}$. For
$\mathbf{(M1)}$ and $\mathbf{(M3)}$, reordering could in principle revive a writable record that the
original order had buried under a later read-only parent: if $\mathrm{dst}(m_\iota)$ is writable,
$\mathrm{dst}(m_{\kappa})\preceq\mathrm{dst}(m_\iota)$ is read-only and $\kappa>\iota$, then after a
depth sort $m_\kappa$ precedes $m_\iota$ and longest-prefix lookup selects the writable record. The
pass detects exactly this configuration — a non-read-only mount with a strictly later read-only
ancestor — and restricts that record to read-only before the sort, or rejects when its operation
admits no read-only form (`src/sandbox_verify/harden/bwrap_hardener.py:282–307`). Hence no $q$ loses
$\mathrm{rw}(M,q)=\mathsf{ro}$. $\mathbf{(M2)}$ and $\mathbf{(M4)}$ speak of the presence of records,
which a permutation preserves. $\square$

**Definition 7.18 (the bwrap invariant).**

$$
I_{\rm bwrap}(F,\eta)\iff
\mathbf{(M1)}\wedge\mathbf{(M2)}\wedge\mathbf{(M3)}\wedge\mathbf{(M4)}
\ \wedge\ \underbrace{\forall o\in\mathcal O\cap H_P.\ v(F,o)=v(F_0,o)}_{\text{(P)}} .
$$

**Theorem 7.19 (bwrap unbounded soundness).** Assume $\mathbf{(C\text{-}cover)}$,
$\mathbf{(C\text{-}disj)}$, $\mathbf{(C0)}$ strengthened by N6's clause that teardown removes only
plan-owned resources, and let $Q'$ be an accepted output of $\mathcal T_{\rm bwrap}$ satisfying
$\mathbf{(M1)}$–$\mathbf{(M4)}$. Then
$I_{\rm bwrap}$ is a soundness invariant and P1 and P3 hold at every finite $k\ge0$.

*Proof.* $\mathbf{(V0)}$: $\mathbf{(M1)}$–$\mathbf{(M4)}$ hold of the accepted plan by hypothesis and
Lemma 7.17; (P) is an identity at $F_0$.

$\mathbf{(V1)}$: $\mathbf{(M1)}$–$\mathbf{(M4)}$ are predicates of $M$, $\mathrm{Syn}$ and the
*words* in $D^w_P\cup H_P$, $D^r_P$ and $\mathrm{Front}(F_0,o)$, none of which any request rule
writes: $M$ by Lemma 4.13, $\mathrm{Syn}$ and $\Pi$ likewise, and $\mathrm{Front}$ by §0. For (P),
suppose $v(F',o)\neq v(F,o)$ for some $o\in\mathcal O\cap H_P=H_P$, which $\mathbf{(M1)}$ covers by
the union above. As in Theorem 7.13 the responsible rule records $o\in W_e$, which
$\mathbf{(M1)}$ and Lemma 4.8 forbid when
$\mathrm{rw}(M,o)=\mathsf{ro}$, and which Definition 4.9's first clause forbids when
$\neg\mathrm{vis}(M,o)$. Creation at a $\mathrm{Slot}$ target is excluded by $\mathbf{(M4)}$ through
Lemma 4.13's argument: the placeholder makes $\mathrm{resolve}_\theta$ return $\mathrm{Found}$, so
\textsc{Cr}, \textsc{Mk} and \textsc{Sy} are blocked by \textsc{Cr-Exist} and \textsc{Ln} by its
$\mathrm{Slot}$ premise.

$\mathbf{(V2)}$: $\mathrm{PD}_{\rm bwrap}(Q',\cdot)$ is immediate from $\mathbf{(M1)}$ and
$\mathbf{(M2)}$ with Definition 4.9 — a write atom at a $\mathsf{ro}$ or invisible location is denied
by the second or first clause, a read atom at an invisible location by the first; for $\mathbf{(M2)}$'s
substitute case the read observation is of the substitute, which by Lemma 4.4 is the pinned
plan-owned object and not the host object at $q$. Corollary 7.6 concludes.

$\mathbf{(V3)}$: teardown unmounts and removes only plan-owned resources, so the host value at
$h\in H_P$ is the value $F$ carries at $h$ beneath the namespace, which (P) fixes to $v(F_0,h)$.

Theorem 7.3 applies. $\square$

**Remark 7.20 (what H-BWRAP-2 alone does not give).** H-BWRAP-2 restricts every mount whose
destination *is* a protected target or lies *below* one (`src/sandbox_verify/harden/bwrap_hardener.py:279`); it does not
restrict a mount at a proper ancestor. $\mathbf{(M3)}$ is therefore a genuine side condition and not a
consequence of the pass. Two structural ways to discharge it are available in the model: masking the
frontier explicitly, or Corollary 4.11's antichain-of-distinct-roots plan, under which every
cross-destination $\mathtt{rename}$ fails with $\textsc{exdev}$ and immobility holds with no unlink
guard at all. A plan with a single writable bind covering the whole workspace discharges neither, and
§8 records that as the residual. The corresponding refusal mechanism is H-BWRAP-3: a protected name
whose parent would have to be widened is recorded as a refused parent, and every mount at that parent
is then restricted or the plan rejected (`src/sandbox_verify/harden/bwrap_hardener.py:111–122,283–307`).

### 7.5 $I_{\rm Landlock}$: a genuinely dynamic invariant, and its collateral cost

**Lemma 7.21 (enlarging the handled set does not enlarge a grant).** Let
$\mathcal H'=(\mathcal H_0\cap\mathcal A_\alpha)\cup\mathcal G$ for any
$\mathcal G\subseteq\mathcal A_\alpha$, and let each rule's hardened mask be

$$
\mathrm{mask}'(i)=\mathrm{proj}_\alpha\bigl((J_0(i)\cap\mathcal H_0)\cap\mathcal H',\ K(i)\bigr)
\ \setminus\ \mathrm{remove}(i),
$$

with $\mathrm{remove}(i)\subseteq\mathcal A_\alpha$ arbitrary. Then
$\mathrm{mask}'(i)\subseteq J_0(i)$ for every $i$, hence
$\mathrm{granted}(F,J',i)\subseteq\mathrm{granted}(F,J_0,i)$ for every $F$ and $i$, and for every
atom $\alpha^\sharp$,
$\mathrm{dec}_{\rm Landlock}(Q',\alpha^\sharp)=\mathsf{allow}\Rightarrow
\mathrm{dec}_{\rm Landlock}(Q_0,\alpha^\sharp)=\mathsf{allow}$.

*Proof.* $(J_0(i)\cap\mathcal H_0)\cap\mathcal H'\subseteq J_0(i)$, and $\mathrm{proj}_\alpha$ is
either the identity or intersection with $\mathcal F_\alpha$ (Definition 5.5), so it is contractive;
set difference is contractive. Hence $\mathrm{mask}'(i)\subseteq J_0(i)$, and
$\mathrm{granted}$ is a union of pointwise-smaller sets (Definition 5.7). For the decision, suppose
$\mathrm{need}\cap\mathcal H'\subseteq\mathrm{granted}(F,J',i)$. Then
$\mathrm{need}\cap\mathcal H_0\subseteq\mathrm{need}\cap\mathcal H'$ requires
$\mathcal H_0\cap\mathcal A_\alpha\subseteq\mathcal H'$, which holds by construction; combined with
$\mathrm{granted}(F,J',i)\subseteq\mathrm{granted}(F,J_0,i)$ this gives
$\mathrm{need}\cap\mathcal H_0\subseteq\mathrm{granted}(F,J_0,i)$, i.e. $Q_0$ allows. $\square$

The inner intersection with $\mathcal H_0$ is the load-bearing one and is not decoration. Without it,
adding a bit to $\mathcal H$ would *activate* a grant bit that the input layer carried but never
handled, turning a silent right into an enforced grant and breaking Proposition 7.8 for this backend.
The pass applies exactly that double intersection
(`src/sandbox_verify/harden/landlock_hardener.py:151–152`) and asserts afterwards that no rule
exceeds the handled set (`src/sandbox_verify/harden/landlock_hardener.py:217–218`).

**Definition 7.22 (the Landlock invariant).** With $\mathcal H$, $J$ and $\alpha$ those of the
hardened ruleset put

$$
I_{\rm Landlock}(F,\eta)\iff
\underbrace{\forall i\in I.\ \mathrm{granted}(F,J,i)\cap\mathcal H
 \subseteq\mathrm{granted}(F_0,J,i)\cap\mathcal H}_{\text{(G) grant monotonicity}}
\ \wedge\ \underbrace{\forall o\in\mathcal O\cap H_P.\ v(F,o)=v(F_0,o)}_{\text{(P)}} .
$$

**Theorem 7.23 (Landlock unbounded soundness).** Assume $\mathbf{(C\text{-}cover)}$,
$\mathbf{(C0)}$, $\alpha\ge2$, and let $Q'$ be an accepted output of $\mathcal T_{\rm Landlock}$,
so that by H-LL-1 $\texttt{REFER}\in\mathcal H\subseteq\mathcal A_\alpha$ and every rule mask is a
subset of $\mathcal H$, by H-LL-2 every grant covering or covered by a protected path has
$\mathcal W_\alpha$ removed and every grant covering a missing-target ancestor has
$\mathcal C_{\rm mk}$ removed, and by H-LL-3
$\mathrm{dom}(J)$ contains no object whose resolution path traverses a workload-modifiable symbolic
link. Assume further the *static* denial

$$
\mathbf{(C\text{-}LL)}\qquad
\forall q\in D^w_P\cup H_P\ \forall\alpha^\sharp\in\mathrm{At}^w(q).\
\mathrm{need}(\alpha^\sharp)\cap\mathcal H\not\subseteq\mathrm{granted}(F_0,J,i_{\alpha^\sharp}),
$$

and the analogue for $D^r_P$. Then $I_{\rm Landlock}$ is a soundness invariant and P1 and P3 hold at
every finite $k\ge0$.

*Proof.* $\mathbf{(V0)}$: (G) is an identity at $F_0$ and so is (P).

$\mathbf{(V1)}$: (G) is Theorem 5.15, whose hypothesis $\alpha\ge2\wedge\texttt{REFER}\in\mathcal H$
H-LL-1 establishes; its induction step is exactly the preservation argument required here, with the
$\mathrm{refer\_ok}$ premise of Definition 5.14 supplying clause (iii) at each cross-directory
\textsc{Rn} or \textsc{Ln}. Under $\mathbf{(A\text{-}refer)}$ the alternative branch
$\texttt{REFER}\notin\mathcal H$ cannot arise in an accepted plan, and would in any case yield
$\mathrm{error}(\textsc{exdev})$ rather than a grant change. (P) is preserved by the same argument as
in Theorem 7.13, with $\mathbf{(V2)}$ below supplying the denial of each write atom at $o$ — note the
order of reasoning: (G) is established first and is what makes the denial survive to the next state.
H-LL-3 is what forbids the remaining escape, a rule attached to an object reachable only through a
symbolic link the workload can retarget; with it, Lemma 5.18's inode-keying is not merely a statement
about resolution but about $\mathrm{dom}(J)$ as well.

$\mathbf{(V2)}$: let $s=(F,\eta)\models I_{\rm Landlock}$ and $q\in D^w_P\cup H_P$ with write atom
$\alpha^\sharp$ evaluated at $i$. By (G),
$\mathrm{granted}(F,J,i)\cap\mathcal H\subseteq\mathrm{granted}(F_0,J,i)\cap\mathcal H$, so
$\mathbf{(C\text{-}LL)}$ gives
$\mathrm{need}(\alpha^\sharp)\cap\mathcal H\not\subseteq\mathrm{granted}(F,J,i)$ and Definition 5.8
returns $\mathsf{deny}$. Hence $\mathrm{PD}_{\rm Landlock}(Q',F)$ holds at every state satisfying the
invariant, and Corollary 7.6 concludes. This is the step Table 7.A predicts cannot be made static:
$\mathbf{(C\text{-}LL)}$ constrains $F_0$ only, and (G) is what transports it along the run.

$\mathbf{(V3)}$: as in Theorem 7.13, since the Landlock backend installs no namespace and
$\mathbf{(C0)}$ excludes setup and teardown writes. $\square$

**Theorem 7.24 (collateral cost of shared-ancestor tightening).** Let $x$ be a directory carrying a
hardened rule and let $o=xn\in D^w_P$ be a protected name whose $F_0$-resolution is a $\mathrm{Slot}$,
so that H-LL-2 removes $\mathcal C_{\rm mk}$ from every rule
whose path covers $x$. Write $\mathrm{Cr}(Q)=\{\,y\ :\ \mathtt{create\_file}(y)\ \text{is authorized
by}\ Q\ \text{at}\ F_0\,\}$. Then

$$
\mathrm{Cr}(Q')\ =\ \mathrm{Cr}(Q)\setminus\bigl\{\,xn'\ :\ n'\in N,\ E_0(x,n')\ \text{undefined}\,\bigr\},
$$

and the removed set is a strict superset of $\{o\}$ whenever $x$ admits any second vacant name — that
is, whenever $N$ is infinite or $x$ has at least two vacant entries. The same statement holds for
$\mathcal W_\alpha$ removal with ${\downarrow}x$ in place of the vacant names of $x$, so a protected
leaf costs write authority on its **siblings** as well.

*Proof.* By Definition 5.8 a $\textsf{wr-create}$ atom at $xn'$ of kind $\mathrm{reg}$ is evaluated at
the parent $x$ and needs $\texttt{MAKE\_REG}$, which by Definition 5.7 is drawn from
$\mathrm{granted}(F_0,J,x)=\bigcup_{a\in\mathrm{Anc}(F_0,x)}J(a)$. H-LL-2 removes the bit from every
rule whose path covers $x$, hence from every $a\in\mathrm{Anc}(F_0,x)\cap\mathrm{dom}(J)$, hence from
the union. Since $\texttt{MAKE\_REG}$ carries no name parameter, the removal applies uniformly to
every vacant $n'$, and no other name's authorization changes because the removal touches only rules
covering $x$. Strictness is immediate from the displayed equality once a second vacant name exists.
The $\mathcal W_\alpha$ claim is the same computation with the "covers or is covered by" test of
`src/sandbox_verify/harden/landlock_hardener.py:163–167`, which reaches every rule in the covering chain and therefore every
object in ${\downarrow}x$ that inherits from it. $\square$

**Corollary 7.25 (the tradeoff is forced, not a design slip).** No ruleset achieves
$\mathrm{Cr}(Q')=\mathrm{Cr}(Q)\setminus\{o\}$. By Lemma 5.16 no rule can be attached to $o$, since
$o$ has no object and a `PATH_BENEATH` rule is built from an opened descriptor; by Corollary 5.17 the
finest grant authorizing $\mathtt{create\_file}(o)$ is $\texttt{MAKE\_REG}$ at $d$, which authorizes
every name under $d$. Hence exact single-name creation scope is not expressible in
$\llbracket Q\rrbracket_{\rm Landlock}$ and the only sound options are the collateral removal of
Theorem 7.24 or N4's scope diagnostic — the acceptance decision `docs/audit-catalog.md` §4.3
prescribes. The pass takes the first and *reports* it, at `warning` severity with the removed flag
names recorded (`src/sandbox_verify/harden/landlock_hardener.py:168–175`); the cost is therefore disclosed in the installation
record rather than silently absorbed. The corresponding cost for SBPL is nil, because
$\mathrm{Sat}_\pi(\mathrm{Literal}(o),\cdot)$ names $o$ exactly and H-SBPL-3's guard carries no
$\mathrm{VnodeType}$ conjunct; for bwrap it is the placeholder's occupancy of $o$, which costs the
name itself and nothing else (Lemma 4.13). This three-way difference is the sharpest expressiveness
separation the model produces, and §8 records it as a scope limit rather than a defect.

### 7.6 Descriptor operations and mandatory separate layers

**Proposition 7.26 (N7 is a layer obligation for two of three backends).** $\mathrm{dec}_{\rm bwrap}$
ignores $\textsf{fcntl}$ entirely (§4.3) and $\mathrm{need}(\textsf{fcntl})=\varnothing$ for Landlock
(Definition 5.8). Hence for $b\in\{\mathrm{bwrap},\mathrm{Landlock}\}$ no choice of $Q_b$ makes
$\mathrm{PD}_b$ exclude a $\textsf{fcntl}$ atom, and the third disjunct of $\neg\mathrm{P1}@o^\star$
is realizable at $k=1$ for every plan. Theorems 7.19 and 7.23 therefore establish the two *location*
conjuncts of P1 unconditionally and the context-predicate conjunct only relative to a separately
installed layer whose installation record reports `installed` rather than `degraded`.

*Proof.* Immediate from the two cited definitions together with Lemma 7.4, whose $\mathtt{fcntl\_op}$
row has $R_e=W_e=\varnothing$: the atom is present in $\mathrm{Req}$ but no backend decision
constrains it. $\square$

This is why Table 7.B lists H-SBPL-4 against N7 for SBPL and why the other two backends carry N8's
"reject an … absent mandatory layer" instead. The model assigns $\mathrm{Cmd}$ no interpretation
(§3.6), so the obligation is coverage of a *declared* $S^\star$, never a claim about what a numeral
means.

### 7.7 The combined theorem, and how §6 and §7 compose

**Theorem 7.27 (unbounded hardened soundness).** Let $b\in\{\mathrm{SBPL},\mathrm{bwrap},
\mathrm{Landlock}\}$, let $\mathcal T_b$ accept with protected family $\mathcal S$ satisfying
$\mathbf{(C\text{-}cover)}$, and assume the backend's side conditions —
$\mathbf{(C\text{-}read)},\mathbf{(S0)}$ for SBPL; $\mathbf{(M1)}$–$\mathbf{(M4)}$ and
$\mathbf{(C\text{-}disj)}$ for bwrap;
$\mathbf{(C\text{-}LL)}$ and $\alpha\ge2$ for Landlock — together with $\mathbf{(C0)}$ and, for the
context-predicate conjunct of P1 on bwrap and Landlock, an installed descriptor layer. Then for every
finite $k\ge0$,

$$
\forall\rho\in\mathrm{Runs}^{\le k}_b\ \forall e\in\mathrm{Eff}_b(\rho).\
R_e\cap D^r_P=\varnothing\ \wedge\ W_e\cap D^w_P=\varnothing,
$$

and, for every normally terminating $\rho$ and every $h\in H_P$,
$v(F_\rho,h)=v(F_0,h)$. In particular $\mathrm{ECVP}(P,b,\Pi,o^\star,k)$ is **false** for every
$o^\star$, every $\Pi\in\{\mathrm{P1},\mathrm{P3}\}$ and every $k$, including $k=\infty$.

*Proof.* Theorems 7.13, 7.19 and 7.23 supply a soundness invariant in each case; Theorem 7.3 lifts it
to every finite $k$. The $\mathrm{ECVP}$ claim is the contrapositive of Definition 6.2 with the
single-target restrictions of Definition 6.1: $\neg\mathrm{P1}@o^\star$ requires an effect meeting
$D^r_P$ or $D^w_P$ at $o^\star$, or a context-predicate failure; $\neg\mathrm{P3}@o^\star$ requires
$v(F_\rho,o^\star)\notin\{\bot,v(F_0,o^\star)\}$. All are excluded. $\square$

**Corollary 7.28 (the two results are complementary and the composition is not circular).** Theorem
T2 bounds the *search* needed to falsify a plan; Theorem 7.27 removes the need to search a *hardened*
plan. Neither proof uses the other: §6 reasons about shortest witnesses under
$\mathbf{(H1)}$–$\mathbf{(H5)}$ and never mentions $I_b$; §§7.3–7.5 reason about reachable states
under $\mathbf{(V0)}$–$\mathbf{(V3)}$ and never mention $k^\star$. The intended workflow uses them in
sequence and in opposite modes: on an *unhardened* upstream plan, T2 certifies that a depth-4
single-target search is complete, so a found witness is a real defect and an exhausted search is
evidence of its absence at that scope; on the *hardened* plan, Theorem 7.27 discharges the obligation
outright and no search is run. The hypothesis sets are disjoint in an informative way —
$\mathbf{(H1)}$ asks the verifier to *control* its fixtures, $\mathbf{(C\text{-}cover)}$ asks the
compiler to *cover* its protected set — so neither result's failure mode is the other's.

**Proposition 7.29 (hardening does not establish P2).** Base §4's P2 proof rule asks for a relation
between the two prepared initial states, equality of observations at related states, and matching
one-step successors. The hardening passes establish no such relation, and no choice of plans can,
because the three interpretations differ in expressive power at points P2 compares: exact single-name
creation scope is expressible in SBPL (Lemma 3.4, H-SBPL-3) and in bwrap (Lemma 4.13) but **not** in
Landlock (Corollary 5.17, Corollary 7.25); and $\textsf{fcntl}$ is expressible in SBPL but in neither
of the other two (Proposition 7.26). Hence P2 can hold only on the fragment of $O_b$ avoiding both,
and Corollary 6.7's $k\le4$ difference-witness bound is the tool for the remainder. What §7 does give
is that each side independently satisfies P1 and P3 at every length, so a P2 difference between two
hardened plans is a difference in *permitted* behaviour, never in *denied* behaviour.

*Proof.* The two expressiveness claims are the cited results; the conclusion is their conjunction
with P2's requirement of equal reachable judgment sets. $\square$

**Table 7.C. Per-class closure: which hardening clause removes which witness class of Table 6.A.**

| Class | $k$ | Removed by | Invariant clause used | Residual recorded in §8 |
| --- | ---: | --- | --- | --- |
| K0 · setup-time write | 0 | nothing in §7 | — | $\mathbf{(C0)}$ is a harness property, outside every pass |
| K1a · direct access | 1 | H-SBPL-1 + $\mathbf{(C\text{-}read)}$, discharged by H-SBPL-3 for declared read selectors and by H-SBPL-6 where the covering clause is present but doubly escaped; $\mathbf{(M2)}$; $\mathbf{(C\text{-}LL)}$ | $\mathrm{PD}_b$ | read denial for SBPL rests on the input profile only where the caller declares no read selector |
| K1b · precedence inversion | 1 | H-SBPL-1 | Proposition 3.9 via (S1), (S2) | none |
| K1c · depth-cutoff escape | 1 | H-SBPL-2/3 symbolically; H-BWRAP-4 by rejection | target guard language is $L(e)$, not $\mathrm{Enum}_\delta$ | a node-count budget violates $\mathbf{(H5)}$ |
| K1d · writable mask | 1 | H-BWRAP-2 | $\mathbf{(M1)}$ with Lemma 4.8 | — |
| K1e · missing-deny creation | 1 | H-SBPL-3; H-BWRAP-3/4; H-LL-2 | target guard at every kind; $\mathbf{(M4)}$; ancestor tightening | Landlock pays Theorem 7.24's collateral |
| K1f · `fcntl` noncompliance | 1 | H-SBPL-4 | Lemma 3.17, Corollary 7.15 | bwrap and Landlock need a separate layer |
| K2 · ancestor relocation | 2 | H-SBPL-2; $\mathbf{(M3)}$; H-LL-1 at $\alpha\ge2$ | Theorem 3.14; Corollary 4.11; Theorem 5.15 | $\alpha=1$ rulesets must be rejected, not compiled |
| K3a · persistent restoration | 3 | as K2 plus (P) | the restoration step cannot re-establish a denied write | — |
| K3b · symlink indirection | 3 | H-SBPL-3 (canonical-path keying); H-BWRAP-2; H-LL-3 | Proposition 2.6; $\mathbf{(M1)}$; $\mathrm{dom}(J)$ restriction | requires $\mathbf{(A\text{-}canon)}$ for SBPL |
| K4a · compound creation | 4 | as K2 plus H-SBPL-3 / $\mathbf{(M4)}$ | the make-parent step is itself a denied $\textsf{wr-create}$ | — |
| K4b · compound replacement | 4 | as K2 plus the target guard at every kind | the vacate step is a denied $\textsf{wr-unlink}$ | — |

Every row but the first is closed by a clause of one of the three invariants, and the first is closed
by nothing: a plan whose *preparation* writes into $H_P$ violates P3 before the first request, and no
transformation of the prepared program can repair it. That is the honest reading of base §3.3's
decision to account preparation effects against $F_0$, and it is the first entry of §8.

---

## 8. Model-boundary assumptions and relaxation analysis

Every theorem of §§6–7 is a theorem about the model of §§2–5. This section lists what that model
assumes, where each assumption is used, and — the point of the section — what is *lost* when each is
relaxed. Three kinds of hypothesis are kept apart, because they fail for different reasons and cost
different things:

* $\mathbf{(A\text{-}\cdot)}$ **model assumptions** about kernel behaviour, each carrying an
  oracle status under the evidence convention of `docs/audit-catalog.md` §3;
* $\mathbf{(H1)}$–$\mathbf{(H5)}$ **completeness hypotheses** about the verifier's admissible
  snapshot set, used only by Theorem T2;
* $\mathbf{(C\cdot)}$, $\mathbf{(M\cdot)}$, $\mathbf{(S0)}$ **soundness side conditions** about the
  prepared plan and the harness, used only by §7.

No assumption below is shared between the two theorems except the model assumptions, and §8.4 records
that even there the *directions* differ.

### 8.1 Model assumptions

**Table 8.A. The six model assumptions.**

| Tag | Statement | Introduced | Used by | What breaks when it fails | Oracle status |
| --- | --- | --- | --- | --- | --- |
| $\mathbf{(A\text{-}canon)}$ | the resolver appends the *stored* spelling for an existing edge and the *requested* spelling for a vacant final component | §2.1 | Proposition 2.6, Lemma 3.4's use on canonical paths, Theorem 7.13, class K3b | on a case-sensitive volume, case variants are distinct canonical paths, so a single $\mathrm{Literal}$ guard no longer covers them and K1a is realizable at $k=1$; the repair is per-spelling guard emission (N4's `pathSpellings`, `S6:95–117`), which multiplies the guard count by the class size | `NEEDS-MACOS-ORACLE` |
| $\mathbf{(A\text{-}atomic)}$ | a denied or failed atomic request has no persistent filesystem effect | §2.4 | Remark 7.2, hence the two inert branches of $\mathbf{(V1)}$ in all three soundness proofs | $\mathbf{(V1)}$ acquires two further cases; a partially applied $\mathtt{rename}$ in particular would break (R) of Definition 7.12 without any authorized write, so Theorem 3.14 would no longer imply frontier rigidity | `NEEDS-MACOS-ORACLE`, `NEEDS-LINUX-ORACLE` |
| $\mathbf{(A\text{-}order)}$ | $\mathrm{dec}_{\rm SBPL}=\mathrm{eval}^{\rm ord}_{\rm SBPL}$, last match wins | §3.4 | Theorem T2's class K1b; **not** used by §7, by Corollary 7.14 | T2's tightness argument loses the K1b row, so $k=1$ is still attained by K1a and the constant is unchanged; §7 is unaffected, which is the whole point of Definition 3.8 | `NEEDS-MACOS-ORACLE` |
| $\mathbf{(A\text{-}occlude)}$ | a mount at $x$ with index $s$ occludes every record at $y\succeq x$ with smaller index | §4.3 | Definition 4.5, Proposition 4.7, Lemma 7.17 | $\mathrm{live}(M)$ and $\mathrm{mount\_of}$ are no longer the lookup, so $\mathbf{(M1)}$–$\mathbf{(M3)}$ stop being checkable from the plan text and Theorem 7.19 loses $\mathbf{(V0)}$ | `NEEDS-LINUX-ORACLE` |
| $\mathbf{(A\text{-}inherit)}$ | $\mathrm{granted}(F,J,i)=\bigcup_{a\in\mathrm{Anc}(F,i)}J(a)$, rights accumulate downward | §5.2 | Definitions 5.7–5.8, Lemma 5.10, Theorem 5.15, Theorem 7.23, Theorem 7.24 | the whole Landlock section is re-derived; if inheritance were *not* downward-accumulating, Corollary 5.17's forced collateral would disappear and Theorem 7.24's cost with it, so this assumption is the one whose failure would *improve* the tradeoff | `NEEDS-LINUX-ORACLE` |
| $\mathbf{(A\text{-}refer)}$ | at $\alpha\ge2$ with $\texttt{REFER}\notin\mathcal H$, every cross-directory $\mathtt{rename}$ and $\mathtt{link}$ yields $\mathrm{error}(\textsc{exdev})$ | §5.4 | Theorem 5.15's excluded branch, $\mathbf{(V1)}$ of Theorem 7.23 | the excluded branch returns: cross-directory relocation becomes *unconstrained* rather than refused, Corollary 5.12's laundering applies, and (G) of Definition 7.22 fails at the first cross-directory $\mathtt{rename}$ | `NEEDS-LINUX-ORACLE` |

The failure directions are not uniform. $\mathbf{(A\text{-}refer)}$ and $\mathbf{(A\text{-}atomic)}$
fail *against* the defence — relaxing them admits runs the model excludes. $\mathbf{(A\text{-}order)}$
fails harmlessly for §7 by construction. $\mathbf{(A\text{-}inherit)}$ is the one whose failure would
relax a *cost* rather than a guarantee.

### 8.2 Completeness hypotheses

**Table 8.B. The five hypotheses of Theorem T2.**

| Tag | Statement | Used in | What is lost when relaxed |
| --- | --- | --- | --- |
| $\mathbf{(H1)}$ | reachability closure of $\mathrm{Adm}$ | Lemma E1, Lemma E2, Theorem T2 | **Theorem T2 fails outright.** With $\mathrm{Adm}$ a pristine fixture, base §5.3's chain family reapplies verbatim: the witness must build any configuration the fixture lacks, one level per step, and no universal $k^\star$ exists (Remark 6.3). This is the single load-bearing hypothesis and the one that confines T2 to harnesses that materialize their own fixtures |
| $\mathbf{(H2)}$ | closure under deletion of subtrees outside $\mathrm{Ret}$ | Lemma E1's quotienting step | the node-count bound $\lvert I^\ast\rvert\le2D_{\rm sel}(P)+5+\lvert M_Q\rvert$ is lost; the *length* bound $k^\star=4$ survives, since Lemma E2 never deletes a node. A verifier that must retain a large fixed tree therefore keeps completeness and loses only the small-model property |
| $\mathbf{(H3)}$ | closure under replacing a path by a shorter representative of the same residual vector | Lemma E1's contraction step | the depth bound $\operatorname{depth}(F_0^\ast)\le D_{\rm sel}(P)+2$ is lost, and with it the claim that the witnessing snapshot is computable from the policy's *syntax*. The length bound survives for any snapshot the verifier can in fact build, so T2 degrades from "short witness over a small snapshot" to "short witness over the given snapshot" |
| $\mathbf{(H4)}$ | plan locality: snapshots agreeing on $\mathrm{Ret}$ compile to plans agreeing there | Lemma E1's plan-transport step | the contracted snapshot may compile to a *different* plan, so the witness is not transported and Lemma E1's conclusion fails. $\mathbf{(H4)}$ is base §3.3's compiler contract being a function of $(P,F_0,\theta)$ restricted to the part of $F_0$ preparation reads; a compiler consulting ambient state outside $F_0$ — an environment variable, a clock, a random temporary name — violates it |
| $\mathbf{(H5)}$ | every enumeration cutoff is a bound on *depth*, not on node count | Lemma E1 with $\mathbf{(H2)}$ | a node-count quota makes deletion of an out-of-$\mathrm{Ret}$ subtree *free budget* for an in-$\mathrm{Ret}$ node, so the contracted snapshot can be enumerated where the original was not, and the witness is destroyed rather than transported. The consequence is that $\mathbf{(H2)}$ and $\mathbf{(H4)}$ no longer compose, and Lemma E1 must be restated with the quota as a parameter |

$\mathbf{(H5)}$ is attested by the shape of the real inputs rather than assumed: `mandatory_deny_search_depth`
is a depth (`src/sandbox_verify/extractors/sandbox_runtime.py:106`) and `effective_glob_scan_depth`
with `merge_glob_scan_max_depth` take the maximum of two finite *bounds* and give unbounded scans
priority (`C7:222–262`). No quota of the node-count form occurs in the pinned corpus, so
$\mathbf{(H5)}$ is a recorded property of the inputs, not a wish.

### 8.3 Soundness side conditions

**Table 8.C. The side conditions of §7.**

| Tag | Statement | Backend | What is lost when relaxed |
| --- | --- | --- | --- |
| $\mathbf{(C0)}$ | neither $\mathrm{eval\_setup}$ nor $\mathrm{finish}_b$ writes at any $h\in H_P$, and teardown removes only plan-owned resources | all | class K0 becomes realizable at $k=0$ and P3 fails before the first request. **No transformation of a prepared program can repair this**, because base §3.3 accounts preparation effects against $F_0$ and the request count starts after preparation; the pinned corpus shows the shape of the risk in `touch`-style fixture creation and temporary-file writes (`G2:120–138,151–161,327–350`, `G5:175–199`). $\mathbf{(C0)}$ is a property of the *harness*, and the only honest response is to audit preparation separately — which is why Table 7.C's first row is closed by nothing |
| $\mathbf{(C\text{-}cover)}$ | $D^w_P\cup H_P\subseteq L(\mathrm{br}(\mathcal S))$ | all | $\mathrm{PD}_b$ fails at the uncovered paths and all three theorems lose $\mathbf{(V2)}$. This is the obligation the hardener cannot check for itself: it receives $\mathcal S$ and has no access to $P$'s denotation, so coverage must be established where $\mathcal S$ is built |
| $\mathbf{(C\text{-}read)}$ | a deny clause of the accepted profile has a language covering $D^r_P$ | SBPL | H-SBPL-2 emits *write* guards only; H-SBPL-3 adds a $\textsf{file-read*}$ denial exactly at the targets declared through `protected_read_paths` / `protected_read_patterns`, so read soundness rests on the input profile for the undeclared remainder and on the pass for the rest. Relaxing this leaves K1a realizable at $k=1$ with no hardening defect, and the record does not expose the gap: the diagnostic raised for a read-tagged target is the same N4 record as for a write guard (`src/sandbox_verify/harden/sbpl_hardener.py:228–229`), so an *undeclared* read exclusion is invisible in the diagnostics |
| $\mathbf{(C\text{-}disj)}$ | $L(\mathrm{br}(\mathcal S))\cap D^r_P=\varnothing$ | bwrap | Proposition 7.8's read half fails: an appended $\mathsf{roBind}$ at a destination no earlier record covers enlarges $\mathrm{vis}$, so hardening would *permit* a read the input plan denied. A path that is both read-denied and write-protected must be withheld from $\mathcal S$ and masked under $\mathbf{(M2)}$ instead. The condition does not arise for SBPL, whose guards are denials, nor for Landlock, whose grants only shrink (Lemma 7.21) |
| $\mathbf{(S0)}$ | a `default` form denotes the fallback $\delta_0$, not a member of $\mathrm{Match}$ | SBPL | Proposition 7.8's reordering argument fails: a `(deny default)` moved to the front of the rule list would be overridden by a later allow, and the pass would *loosen* the policy. The pass enforces $\mathbf{(S0)}$ syntactically by asserting $\delta_0$ unchanged (`src/sandbox_verify/harden/sbpl_hardener.py:285–288`) |
| $\mathbf{(M1)}$, $\mathbf{(M2)}$, $\mathbf{(M4)}$ | write masking and slot occupancy over $D^w_P\cup H_P$, read occlusion over $D^r_P$ | bwrap | directly the three clauses $\mathrm{PD}_{\rm bwrap}$ and the creation block rest on; each failure is one row of Table 7.C (K1d, K1a, K1e) |
| $\mathbf{(M3)}$ | frontier immobility: every proper ancestor of a protected target is read-only or mount-separated | bwrap | H-BWRAP-2 restricts mounts *at or below* a protected target, never at a proper ancestor (Remark 7.20), so $\mathbf{(M3)}$ is a genuine residual. A plan with a single writable bind covering the whole workspace satisfies neither disjunct, and K2 is realizable at $k=2$ by an ancestor $\mathtt{rename}$ within that one mount. The two structural discharges available are explicit frontier masking and Corollary 4.11's antichain-of-distinct-roots plan |
| $\mathbf{(C\text{-}LL)}$ | for every $q\in D^w_P\cup H_P$ the needed bits are not granted at $F_0$ | Landlock | the static half of $\mathrm{PD}_{\rm Landlock}$; without it (G) transports a *permissive* initial state rather than a restrictive one and Theorem 7.23 concludes nothing |
| $\alpha\ge2$ | the ruleset's ABI admits `REFER` | Landlock | Theorem 5.15 does not apply, Corollary 5.12's grant laundering is unobstructed and K2 is realizable at $k=2$. N8's "reject an unrepresentable mandatory right" is exactly the rule forbidding a silent compilation at $\alpha=1$; the pass rejects when a hard requirement exceeds the available ABI (`src/sandbox_verify/harden/landlock_hardener.py:210–214`) |
| descriptor layer | a separately installed layer constrains $\textsf{fcntl}$ | bwrap, Landlock | by Proposition 7.26 no mount plan and no ruleset can constrain a descriptor command, so the context-predicate conjunct of P1 is realizable at $k=1$ for *every* plan on these two backends. The obligation is N8's mandatory-layer record, and an installation record reading `degraded` rather than `installed` voids that conjunct |

### 8.4 Relaxations that change a theorem

**(R1) Pristine fixtures.** Treated at $\mathbf{(H1)}$ above. The statement worth repeating is the
scope line of §6.1: $(\mathrm{Exi})$ is about verification harnesses that control their fixtures and
says nothing about a deployment whose filesystem is given. Theorem 7.27, by contrast, needs no
control over $F_0$ at all — its hypotheses are about the plan — so the hardening result survives
intact in exactly the setting where T2 does not.

**(R2) Concurrent host mutation.** The transition system of §2.4 is sequential: $F$ changes only by a
request of the sandboxed process. A concurrent host writer breaks the case analysis of Theorem 3.14,
because the frontier can change with no authorized write anywhere in the run, so (R) of Definition
7.12 is not inductive and Theorem 7.13's P3 conclusion fails. The three backends degrade
differently and the difference is informative: bwrap's Lemma 4.4 pin stability *survives*, since a
mount record holds an object identity and not a path, so $\mathbf{(M1)}$–$\mathbf{(M2)}$ continue to
hold of the namespace even as the host path is rebound; SBPL's path-keyed filters do *not* survive,
since $\mathrm{Sat}$ is evaluated on a canonical path whose binding a concurrent writer can move;
Landlock sits between the two, with $J$ inode-keyed (Lemma 5.9) but $\mathrm{granted}$ path-dependent
(Lemma 5.10), so (G) fails exactly at a concurrent cross-directory relocation. A time-of-check to
time-of-use gap between a hardener's `lstat` and the installation is the same phenomenon at setup
time; the bwrap pass narrows it by checking one snapshot twice rather than rescanning
(`src/sandbox_verify/harden/bwrap_hardener.py:347–352`), which bounds the gap but does not close it.

**(R3) Multi-target coordinated traces.** Definition 6.1 confines the violation to one $o^\star$.
Theorem T2 therefore gives **no bound** for a violation that requires damaging two or more targets in
a coordinated order: Lemma E2's role argument is per-target — shape, de-guard, damage, restore are
roles with respect to one frontier — and the roles of two targets need not share a step, so the
compression argument does not compose and the naive bound $4\lvert\mathcal T\rvert$ is not proved
either. The asymmetry with §7 is worth stating plainly, because it runs the *favourable* way:
$I_{\rm SBPL}$, $I_{\rm bwrap}$ and $I_{\rm Landlock}$ are universally quantified over $\mathcal O$
and over all of $D^r_P$, $D^w_P$ and $H_P$, so Theorem 7.27 covers multi-target violations with no
extra hypothesis. Completeness is single-target; soundness is not.

**(R4) Symlink chains longer than the budget.** $L_{\max}$ bounds dereferences per request, with
$L_{\max}=40$ in the reference instantiation (`src/sandbox_verify/extractors/landlock_extractor.py:30`).
A witness needing a longer chain resolves to $\mathrm{Error}(\textsc{eloop})$ and is unrealizable in
the model — so the model *under*-reports here, and a kernel with a larger budget admits witnesses
§6's class table omits. The direction is favourable for §7 and unfavourable for §6: Theorem 7.27's
guard conditions are keyed to canonical paths and hold however long a chain is, whereas T2's
tightness argument assumes every class is realizable within the budget. Note also that a chain is
only useful to a witness when it changes which *ancestor chain* resolution walks (Lemma 5.18), so
budget exhaustion removes a class of witnesses rather than a class of attacks.

**(R5) Non-canonical case folding.** Treated at $\mathbf{(A\text{-}canon)}$. The asymmetry the §2.1
remark promises to record here is this: the assumption *strengthens the defence*, so it is the
optimistic direction for §7's soundness and the pessimistic — hence conservative — direction for §6's
witness existence. Concretely, §7's SBPL conclusion needs either $\mathbf{(A\text{-}canon)}$ or
per-spelling guard emission; §6's class table loses a $k=1$ row and keeps $k^\star=4$. Day-0 kernel
probing on APFS is what put the assumption in the model in this direction, and the model takes no
position on volumes it has not probed.

**(R6) Evaluation-order mismatch.** Treated at $\mathbf{(A\text{-}order)}$. The asymmetry promised at
§3.4 is that Proposition 3.9 makes §7 independent of the convention while §6 is stated under
$\mathrm{eval}^{\rm ord}$ alone. The reason this is the right split, and not an oversight, is that a
witness-existence theorem should assume the *weaker defence* — a convention under which a later broad
allow can override an earlier narrow deny — whereas a soundness theorem must not assume any
convention at all. H-SBPL-1 is what buys the second, and it buys it by establishing (S2), not merely
deny-last order; Remark 3.10 is the two-rule counterexample showing (S2) is not redundant.

**(R7) Kernel ABI and behaviour outside the model.** Four kinds of mismatch are outside every theorem
above. First, a kernel implementing a conflict-resolution, occlusion or inheritance rule other than
the one assumed — covered by Table 8.A, with each row carrying its oracle status. Second, a *bug*: a
kernel that grants an access its own documented rule forbids is not a counterexample to any theorem
here, which is precisely why every behavioural judgment retains `NEEDS-MACOS-ORACLE` or
`NEEDS-LINUX-ORACLE` and why a reported violation requires concrete execution rather than a model
prediction. Third, rights the model records but a kernel may not enforce: Corollary 5.4's
$\texttt{IOCTL\_DEV}$ gap at $\alpha_{\max}=3$ is a *compiler* choice, while whether a kernel enforces
the bit at all is a separate, unprobed question. Fourth, an ABI above the modelled range: the pass
accepts $1\le\alpha\le5$ and raises otherwise
(`src/sandbox_verify/harden/landlock_hardener.py:205–206`), so a sixth ABI version is a model
extension and not a silent widening.

**(R8) Granularity of the request vocabulary.** Two choices in Table 2.A bound what the model can
express. The $\mathtt{open\_write}$ row folds opening and writing into one request; the variant that
splits them into two increases every bound of §6 by at most one — the split adds one step before the
damage step in each class and no class gains a second role — and leaves §7 unchanged, since both
halves require $\textsf{wr-data}@q$ and $\mathrm{PD}_b$ denies it. This discharges the forward
reference of §2.3. Separately, the nine operations contain no *metadata-mutating* request:
$\textsf{wr-mode}$ appears in Definition 2.8 and in the token map of Definition 3.3 but is realized by
no rule of §2.4. A P3 violation visible only as a mode or ownership change at $h\in H_P$ is therefore
outside the model, and Definition 7.12's clause (P) proves preservation only of the kind, contents and
entry binding. Extending the vocabulary with a $\mathtt{chmod}$-style request adds one row to Table
2.A, one $\textsf{wr-mode}$ guard to H-SBPL-3's token list, and one class at $k=1$; the hardener
already denies nothing in that direction, so the extension is a real gap and not a notational one.

**(R9) Expressiveness differences between backends.** Corollary 7.25's three-way separation — exact
single-name creation scope expressible in SBPL and bwrap, not in Landlock; $\textsf{fcntl}$
expressible in SBPL only — is a *scope limit* of P2, not a defect of any backend, and Proposition 7.29
states the consequence: P2 can hold only on the fragment of $O_b$ avoiding both, and Corollary 6.7's
$k\le4$ difference-witness bound covers the remainder. This discharges the forward reference of §7.5.
The collateral cost that Theorem 7.24 quantifies is the price of soundness on the backend that cannot
express the exact scope, and Corollary 7.25 proves it is forced; the alternative permitted by
`docs/audit-catalog.md` §4.1 is rejection with a scope diagnostic, which costs functionality instead.

### 8.5 The asymmetry ledger

**Table 8.D. Which direction each shared assumption cuts.**

| Assumption | Direction it is taken | Favours | Effect on Theorem T2 | Effect on Theorem 7.27 |
| --- | --- | --- | --- | --- |
| $\mathbf{(A\text{-}canon)}$ | attacker weakened | defence | removes a $k=1$ class; $k^\star=4$ unchanged | **required**, or replaced by per-spelling guards |
| $\mathbf{(A\text{-}order)}$ | defence weakened | attacker | **required** for class K1b | not used (Corollary 7.14) |
| $\mathbf{(A\text{-}refer)}$ | attacker weakened | defence | removes cross-directory classes at $\alpha\ge2$ | **required** for (G) |
| $\mathbf{(A\text{-}atomic)}$ | attacker weakened | defence | removes partial-effect witnesses | **required** for Remark 7.2 |
| $\mathbf{(A\text{-}occlude)}$ | neither; it is the definition of lookup | — | used to compute $\mathrm{mount\_of}$ | **required** for $\mathbf{(V0)}$ on bwrap |
| $\mathbf{(A\text{-}inherit)}$ | neither; it is the definition of $\mathrm{granted}$ | — | used by class K2 at $\alpha=1$ | **required**, and it is what forces Theorem 7.24's cost |

The ledger's one uncomfortable row is the first: $\mathbf{(A\text{-}canon)}$ is taken in the direction
that helps the defence and is *required* by the soundness theorem. A reviewer is entitled to read that
as the weakest link, and the answer is the one `docs/audit-catalog.md` §3 prescribes — the assumption
was put in the model after probing a real filesystem, it carries `NEEDS-MACOS-ORACLE` for every volume
not probed, and the repair when it fails is mechanical rather than structural.

### 8.6 Scope

Collecting the three tables: Theorem T2 holds for a verifier that controls its fixtures
($\mathbf{(H1)}$–$\mathbf{(H3)}$), compiles as a function of the snapshot it reads
($\mathbf{(H4)}$), and meters enumeration by depth ($\mathbf{(H5)}$), under the six model
assumptions of Table 8.A, for a violation confined to one target. Theorem 7.27 holds for a plan the
normalization passes accept, whose protected family covers the policy's exclusion and protection sets,
whose preparation and teardown are clean, and — on two of three backends — alongside an installed
descriptor layer; it holds at every finite length, for any number of targets, over any admissible
snapshot. Neither theorem asserts anything about a kernel. Every behavioural clause carries the status
`NEEDS-MACOS-ORACLE` or `NEEDS-LINUX-ORACLE` recorded in `docs/audit-catalog.md` §3, and a soundness
violation or cross-backend divergence is reportable only after concrete execution against a real
kernel confirms the model's prediction.
