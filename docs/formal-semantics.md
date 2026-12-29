# Declarative filesystem policies and compiler refinement

A compiler correctness claim needs three objects. The source language specifies which effects are permitted. An observation function specifies what a client can distinguish. A refinement proof connects each implementation to those objects. A bound on the syntax of the first object alone supplies no bound on the states of the other two.

This specification defines a reference language, an abstract filesystem interface, and proof obligations for a compiler. Its theorems concern that mathematical model. The source evidence below establishes the vocabulary of the interfaces. It supplies neither kernel transition rules nor a finding about any implementation.

## 1. Evidence and conventions

Paths in the table are relative to the project root. Ranges are one-based and inclusive. The revision identifiers are the prefixes recorded in `targets-manifest.json` at lines 11, 18, 25 and 32, respectively. A source label on a definition identifies the part of its vocabulary that has direct evidence. Equations, restrictions on the grammar, and proof hypotheses are definitions of this specification unless explicitly attributed.

| Label | Declaration or documented intent | Source |
| --- | --- | --- |
| A1 | A path entry can carry an explicit literal flag. The schema describes four read and write lists, read exceptions, write exclusions and a configuration option. | `targets/sandbox-runtime/src/sandbox/sandbox-config.ts:90–94,1082–1102` (49abe53d05cc) |
| A2 | The tokenizer distinguishes text, separators, a single name character, a name wildcard, and two recursive wildcard forms. | `targets/sandbox-runtime/src/sandbox/glob-pattern.ts:8–20` |
| A3 | Both parameter records carry read and write restrictions and a configuration option. The macOS path entry distinguishes glob and non-glob forms. | `targets/sandbox-runtime/src/sandbox/macos-sandbox-utils.ts:63–64,84,262–273` and `targets/sandbox-runtime/src/sandbox/linux-sandbox-utils.ts:63–64,88` |
| B1 | The protocol distinguishes access modes, project roots with an optional subpath, temporary roots, and path, glob and special entries. Its glob comment limits the supported access mode. | `targets/codex/codex-rs/protocol/src/permissions.rs:175–181,202–211,577–589` (ad29dc197acc) |
| B2 | An entry has an optional missing-path field. The policy has an optional glob scan depth. | `targets/codex/codex-rs/protocol/src/permissions.rs:242–246,334–338` |
| B3 | A policy record carries rules and path parameters. Separate enums distinguish read from write and literal from subpath. | `targets/codex/codex-rs/sandboxing/src/seatbelt.rs:111–119,314–323` |
| B4 | The Linux argument record includes arguments and mounts. The separate executable selection interface accepts a filesystem policy and a working directory. | `targets/codex/codex-rs/linux-sandbox/src/bwrap.rs:147–154` and `targets/codex/codex-rs/sandboxing/src/bwrap.rs:228–238` |
| C1 | Both builders take resolved paths and a workspace-write option. The option is optional in the macOS type and required in the Linux type. | `targets/gemini-cli/packages/core/src/sandbox/macos/seatbeltArgsBuilder.ts:24–31` and `targets/gemini-cli/packages/core/src/sandbox/linux/bwrapArgsBuilder.ts:22–28` (84cf74b131c2) |
| C2 | The base profile declares version 1 and a default denial. | `targets/gemini-cli/packages/core/src/sandbox/macos/baseProfile.ts:14–15` |
| D1 | The availability type includes an ABI value when available. A prepared ruleset carries ruleset and compatibility fields. | `targets/openshell/crates/openshell-sandbox/src/sandbox/linux/landlock.rs:24–35,101–104` (cc422a58be8d) |

The table separates declarations from their interpretation. For instance, the depth in B2 is an input to a compiler. Its type gives no theorem about the depth of filesystem observations. Similarly, the declaration in C2 does not establish an evaluation order.

## 2. Source language

### 2.1 Paths and patterns

Let $\Gamma$ be a fixed alphabet of name characters excluding slash and NUL. Use Unicode scalar values as characters in this model. Let $N=\Gamma^+\setminus\{\mathtt{.},\mathtt{..}\}$. An absolute path is a word in $X=N^*$. The empty word denotes the root. Write $pq$ for component concatenation, $p\preceq q$ for component prefix, and $|p|$ for the number of components. In particular, a prefix must end at a component boundary.

The grammar draws on A1, A2, A3, B1 and B3. It describes a common mathematical vocabulary, with no requirement that each front end accept every combination. Quoting a character makes it literal. The reference language admits recursive wildcards as whole components only. Finite brace choice is a convenience of this language. No claim of common parser support follows from the grammar.

```text
selector  ::= Literal(path) | Subpath(path) | Glob(pattern)
pattern   ::= "/" | "/" segment ("/" segment)*
segment   ::= "**" | piece+
piece     ::= quoted-character | ordinary-character | "?" | "*"
            | "{" branch ("," branch)+ "}"
branch    ::= piece+
rule      ::= ReadAllow(selector) | ReadDeny(selector)
            | WriteAllow(selector) | WriteDeny(selector)
```

The parse reserves unquoted double star for a whole segment. Names in a brace choice cannot contain separators. Ordinary characters exclude unquoted metacharacters. Parse trees are finite. Character quoting is a lexical operation. For example, `Glob(/reports/{draft,final}/?.txt)` selects either of two intermediate directories and a filename consisting of one character followed by `.txt`.

Define a string language for a piece. A literal denotes its singleton, `?` denotes $\Gamma$, and `*` denotes $\Gamma^*$. Juxtaposition denotes language concatenation and braces denote union of the branch languages. Intersect the resulting segment language with $N$ and lift each accepted name to a one-component word. The recursive segment `**` instead denotes $N^*$, including the empty word. Concatenate segment languages over components, anchoring both ends. Thus a recursive segment between two ordinary segments may consume zero directories. A dot at the start of a name has no special status here.

$$
\begin{aligned}
L(\mathrm{Literal}(p)) &= \{p\},\\
L(\mathrm{Subpath}(p)) &= \{pq\mid q\in X\},\\
L(\mathrm{Glob}(s_1/\cdots/s_n)) &= L_c(s_1)\cdots L_c(s_n).
\end{aligned}
$$

Here $L_c$ is the component-word interpretation above. The zero-segment product is the singleton containing the root. For a finite selector family $E$, put $L(E)=\bigcup_{e\in E}L(e)$ and $\downarrow U=\bigcup_{u\in U}L(\mathrm{Subpath}(u))$ for a set of roots $U$. A literal field and a syntactically identical glob can denote different sets. A compiler must preserve that distinction.

### 2.2 Policy denotation

Use the finite presentation

$$
P=(W,W_w,T,B_R,A_R,D_R,A_W,D_W,G,H,\Phi).
$$

* $W$ contains canonical workspace roots and $W_w\subseteq W$ contains those declared writable. $T$ contains auxiliary writable roots, such as temporary directories. Membership in $T$ alone confers no workspace status (B1, C1).
* $B_R$ is the baseline read region, expressed by selectors. $A_R,D_R,A_W,D_W$ collect the four kinds of rule (A1, A3). These are finite families even when their languages are infinite.
* $G$ is a family of protected selectors. $H$ identifies the canonical workspace locations observed by a host after execution. The distinction between configuration options and general permissions is motivated by A1 and A3. The choice of host observations is a specification parameter.
* $\Phi$ is a finite family of total Boolean predicates on an abstract request context $c$. A context may include an operation, a command identifier and object kind. An empty family imposes no additional constraint. A predicate cannot grant a filesystem permission.

Choose the exception convention described by A1. Model the workspace switch, auxiliary roots and protected set explicitly. The following combinations define the reference policy, including how to combine overlapping roots.

$$
\begin{aligned}
R_P &= (L(B_R)\setminus L(D_R))\cup L(A_R),\\
U_P &= \downarrow(W_w\cup T)\cup L(A_W),\\
W_P &= U_P\setminus (L(D_W)\cup L(G)),\\
D^r_P &= L(D_R)\setminus L(A_R),\\
D^w_P &= L(D_W)\cup L(G),\\
H_P &= L(H)\cap\downarrow W.
\end{aligned}
$$

An ambient read baseline uses the subpath of the root. An empty baseline requires an explicit grant. A read exception discharges the overlapping read denial. A protected write remains excluded even under a writable root. Writing and reading are independent here. An adapter for a language with an implied read grant must encode that grant. The sets $D^r_P,D^w_P$ record effective explicit exclusions. Complements of $R_P,W_P$ can be larger. No assumption requires $H_P\subseteq L(G)$.

A successful observation is a triple $e=(c,R_e,W_e)$ of context and finite sets of canonical read and write locations. Creation counts as writing. A change to a binding and a change to stored content are both effects. A pure command can have empty location sets. Define

$$
\mathrm{Permit}_P(e) \iff
 R_e\subseteq R_P\ \land\ W_e\subseteq W_P\
 \land\ \bigwedge_{\phi\in\Phi}\phi(c).
$$

The source semantics is the set of finite successful observation words all of whose letters satisfy this predicate. It is prefix closed, since dropping a suffix removes conjuncts. This statement concerns authorization. It does not require a permitted operation to succeed on a particular filesystem.

## 3. Filesystem and compilation interfaces

### 3.1 Observable state

Take a filesystem snapshot to be

$$
F=(I,r,K,E,V,B,S,M,J).
$$

Here $I$ is a finite set of object identities with directory root $r$. $K$ assigns directory, regular file or symbolic link to each identity. The finite partial map $E:I_{\rm dir}\times N\rightharpoonup I$ stores a directory entry with its on-disk spelling. An absent slot is an undefined pair in $E$. Giving it an identity would equate the absence of a name with the existence of an object. For a non-root directory, $\mathrm{parent}(i)$ is the unique directory containing its incoming entry in the underlying tree. Regular files may have several incoming entries. Parentage of such a file is a relation. Directory edges are acyclic.

$V$ assigns a volume identity. $B$ maps regular files to content and the metadata visible to the observer. $S$ stores symbolic link text. $M$ records the namespace views, their mount identities, roots and attachment locations. $J$ records any object-indexed rights, indexed also by the policy layer when necessary. Volume, mount and object identity are distinct coordinates. The model can record a cross-device failure separately from a policy denial.

Fix a platform parameter $\theta$ supplying name equivalence per directory, a link expansion budget, a namespace view and a resolver. Require at most one stored spelling in a directory for each equivalence class. The interface

$$
\begin{aligned}
 \mathrm{resolve}_\theta &: \mathcal F \times X \times \mathbb B \to \mathrm{Result},\\
 \mathrm{Result} &::= \mathrm{Found}(i,q,m) \mid \mathrm{Slot}(d,n,q,m)
 \mid \mathrm{Error}(\epsilon)
\end{aligned}
$$

uses the space of snapshots $\mathcal F$ and Booleans $\mathbb B$. For $\mathrm{resolve}_\theta(F,p,f)$ the result identifies an object $i$ or an unoccupied name $n$ in a parent directory $d$, together with the canonical visible path $q$ and mount identity $m$, or reports a typed error $\epsilon$. The Boolean $f$ specifies whether the final symbolic link is followed. A missing intermediate component is an error. In the canonical-case model, existing edges of $q$ use stored labels and a vacant final component uses its requested spelling. Canonicalization belongs to the selected view. One object can have several canonical locations. The link budget bounds dereferences per request and says nothing about the number of ordinary components. These are model assumptions. Establishing them for a particular kernel requires independent evidence.

### 3.2 Transition and observation contracts

Write $\Sigma$ for machine states $s=(F,\eta)$, with $\eta$ holding any process and enforcement state needed to make the next step deterministic for a given request. The abstract request vocabulary is

```text
open_read(p)       open_write(p)       create_file(p)       mkdir(p)
unlink(p)          rename(p,q)         symlink(text,p)      link(p,q)
fcntl_op(handle,command)
```

An operation name specifies a request. Its outcome and its realized effects are separate data. In particular, permission to open a file for writing and a persistent change to its contents are different observations. Use the typed relation

$$
 s \xrightarrow{a\,/\,o} s',
 \qquad o\in\{\mathrm{ok}(e),\mathrm{denied},\mathrm{error}(\epsilon)\}.
$$

For authorization observations, a successful read or write opening records the corresponding access. Successful namespace changes record the affected bindings. An operation on a handle carries its command in the context. A failed atomic request has no persistent filesystem effect. Any change in process state must still be represented. A request with partial effects must expose those effects before an error can be recorded. These conditions define the observation interface. The relation is a parameter of the results below.

Require an **adequate observation map**. Every relevant effect of a successful step must appear in its observation. Every persistent value compared at termination must be available from the host view. Establishing adequacy is a separate obligation from proving that an observation satisfies a predicate. Otherwise an empty effect map would make a proof of authorization vacuous.

### 3.3 Compiler contract

Let $C_b(P,F_0,\theta)$ return a prepared program $Q_b$, an unsupported result or a setup error. Preserve the last two outcomes as distinct results. For a prepared program define

$$
 \llbracket Q_b\rrbracket_b =
 (\Sigma_b,s_b^0,\longrightarrow_b,\pi_b,\mathrm{finish}_b).
$$

The initial state is the result of preparation. The projection $\pi_b$ gives common observations. The function $\mathrm{finish}_b$ yields the persistent host view after normal teardown at an admissible stopping point. Setup and teardown are outside the count of user requests. Account for their persistent effects when comparing to $F_0$.

| Interpretation parameter | Prepared representation evidenced in the sources | Additional obligation for an instantiation |
| --- | --- | --- |
| $\llbracket Q\rrbracket_{\rm SBPL}$ | Profile text and path parameters (B3, C2), with resolved paths supplied by a builder interface (C1) | Give the meaning of a profile and prove that its projected decisions implement the source predicates. |
| $\llbracket Q\rrbracket_{\rm bwrap}$ | Arguments and mount information (B4), with a separate builder option record (C1) | Relate the prepared namespace and its observable effects to the source path space. |
| $\llbracket Q\rrbracket_{\rm Landlock}$ | Prepared ruleset with compatibility information and a separate availability type (D1) | State the supported interface versions and relate rights on objects to source observations for each version. |

These are three parameters of one contract. The declarations do not determine their operational relations. In particular a string of rules, a list of mounts and a ruleset value are insufficient evidence for a theorem about kernel behavior.

## 4. Correctness properties

A run $\rho$ of length $n$ starts at $s_b^0$ and contains $n$ request transitions. Count failed requests as steps. Write $\mathrm{Runs}_b^{\le k}$ for all such runs with $0\le n\le k$ and $\mathrm{Eff}_b(\rho)$ for the sequence of projected successful observations. All comparisons fix the same source policy, initial host snapshot and agreed inputs.

### P1. Compilation soundness

The explicit-exclusion property is

$$
\forall \rho\in\mathrm{Runs}_b^{\le k},\
\forall e\in\mathrm{Eff}_b(\rho),\qquad
R_e\cap D^r_P=\varnothing \ \land\ W_e\cap D^w_P=\varnothing .
$$

Full refinement strengthens the conclusion to $\mathrm{Permit}_P(e)$. It implies the displayed condition because $R_P\cap D^r_P=W_P\cap D^w_P=\varnothing$. The converse need not hold. For instance, a policy can have an empty read baseline and no read rules at all. The explicit read exclusion set is empty while the permitted read set is also empty.

A one-step property quantifies over transitions from the prepared initial state only. For a property first failing at length $j>1$, the preceding $j-1$ steps satisfy it. A structural explanation additionally requires evidence that a relevant state component changed. Length alone does not establish causality.

**Sufficient proof rule.** Supply an invariant $I_b$ holding at $s_b^0$. For every transition from $I_b$, prove preservation of $I_b$ and, on success, permission of the projected effect. Induction on run length proves full refinement for every finite bound. The empty run has no effects. The induction step uses preservation to apply the local permission proof at the last transition.

### P2. Cross-backend equivalence

Fix a common workspace alphabet $Y$ and a partial map $\nu_b$ from platform locations to $Y$ preserving workspace identity and relative components. Specify platform-only prefixes in advance. Drop an effect only if it is entirely outside the observation domain. Retain the workspace part of a mixed effect. An unmapped workspace location makes the comparison undefined. Prefix removal must preserve distinctions between different workspaces.

Let $O_b(s)$ be the set of common judgments true at $s$. A judgment can assert that a given workspace access is enabled as the next successful request, or that a particular workspace value is present. Choose the same convention on both sides. For an enabledness judgment the observed next request is outside the prefix length. For an executed-event judgment include the last projected event in the state, with a fresh initial marker, and count the request.

$$
\begin{aligned}
\mathrm{Reach}_b(k)&=
 \bigcup_{\rho\in\mathrm{Runs}_b^{\le k}} O_b(\mathrm{last}(\rho)),\\
\mathrm{P2}(k)&\iff \mathrm{Reach}_{b_1}(k)=\mathrm{Reach}_{b_2}(k).
\end{aligned}
$$

Compare preparation status separately and require two prepared programs for this equation. Equality of reachable judgments does not imply equality of trace languages. Two systems may reach the same observations in different orders.

**Sufficient proof rule.** Relate the two initial states. Prove equality of observations at related states and a matching one-step successor for every successor on either side, preserving the relation. Induction gives a related endpoint at the same length in each direction. Taking unions proves P2. If internal transitions are hidden, first specify a common request cost and prove that the matching relation preserves that cost.

Three independent input conventions deserve explicit statements in a refinement proof. The first is the denotation of overlapping rules (A1). The second is the domain over which a finite enumeration represents a pattern language (A2, B2). The third is the treatment of names outside the initial directory map (B2). A semantic attribution to one convention requires holding the other inputs fixed and proving that the stated convention accounts for the difference in observations. A difference between representation types establishes none of these attributions.

### P3. Persistent configuration integrity

For each $h\in H_P$, fix a host observation $v(F,h)$ at the canonical workspace location. Its range is a distinguished absence value $\bot$ or a tagged present value containing the host-visible kind, contents and selected metadata. Specify how the host interprets links and whether replacement by an equal-valued object is observable. An observation error is an unknown result unless the contract gives it a meaning. Never identify an error with absence.

For a terminating run let $F_\rho=\mathrm{finish}_b(\mathrm{last}(\rho))$. Absence of persistent creation or modification is

$$
\forall \rho\in\mathrm{Runs}_b^{\le k}\ \text{with normal termination},\
\forall h\in H_P,\quad
v(F_\rho,h)\ne\bot \ \Longrightarrow\ v(F_\rho,h)=v(F_0,h).
$$

Dropping the antecedent also protects against deletion. A final-state equality test is insensitive to transient changes that leave the same final value. A history-sensitive specification would require a different observer. The comparison always uses the original locations, regardless of the identities bound there at termination.

**Sufficient proof rule.** Establish an inductive invariant whose restriction to every admissible termination implies the displayed host condition after teardown. This includes the zero-request case. P1 alone supplies no such implication without a theorem connecting all changes visible to the host with the projected effects and the protected set.

## 5. What a small-scope theorem can establish

A depth cutoff for a set of names, a bound on representative names after abstraction, and a bound on the length of proofs of reachability are different quantities. The distinction affects even a single observation.

### 5.1 Exact depth of the selector languages

Let $m(P)$ be the largest number of components in a written selector or root, counting each recursive segment once. Include any supplied mount anchors if the presentation contains them. Use zero for the maximum of the empty family. For the language of one selector define $d(e)=\sup\{|q|:q\in L(e)\}$, with the empty language handled separately. For nonempty languages,

$$
d(e)=
\begin{cases}
 |p| & e=\mathrm{Literal}(p),\\
 n & e\text{ is an }n\text{-segment glob without a recursive segment},\\
 \infty & e=\mathrm{Subpath}(p)\text{ or a glob with a recursive segment}.
\end{cases}
$$

**Proof.** Every ordinary segment contributes exactly one component, including a segment containing a character star or brace choice. A recursive segment admits a word of every nonnegative length over names. Fix one realization of each remaining segment and vary that length. A subpath can likewise be extended by arbitrarily many components. The supremum for a finite union is the maximum of the nonempty summands. Set difference may reduce that maximum, so it is necessary to specify which language is being bounded. $\square$

Even the depth of a *shortest existing match* cannot be bounded by $m(P)$ for all fixed initial snapshots. Hold the selector `Glob(/**/leaf)` fixed. For each $n$ take a finite rooted chain of $n$ directories named `d` followed by its sole file `leaf`. The only match is at depth $n+1$. The syntax has depth two for every $n$. This argument concerns a positive name query, uses no links and assumes no implementation defect. Contracting that chain would change the input snapshot. Justifying a quotient of the input is a separate proof obligation.

### 5.2 Lemmas for a conditional completeness proof

Fix a family of judgments and represent the information needed to evaluate them in the state. For P1 one may record whether all effects so far satisfy the predicate. For P2 retain the chosen observation interface. For P3 retain the reference host values and the termination observation. In what follows, equality of states includes the observer. Write $O(s)$ for the set of judgments true at a state.

**L1. Trace normalization by commutation.** Suppose requests act as partial deterministic functions on these states. Declare two requests independent only if, at every reachable state, both orders have equal definedness and, where defined, the same resulting state. Then exchanging adjacent independent requests in a run preserves its length, its endpoint and every endpoint judgment. Fix a total order on the finitely many requests appearing in the run. Repeated exchanges of adjacent out-of-order independent requests terminate.

**Proof.** The unchanged prefix reaches the same state. The hypothesis gives equal states after the exchanged pair. Determinism permits the unchanged suffix and gives the same endpoint. Each exchange removes one inversion of the finite word. The inversion count is a natural number. This proves termination, without implying uniqueness or a reduction in length. An observer that distinguishes the intermediate order must be included before testing the hypothesis. $\square$

**L2. Irrelevant-subtree quotienting.** Let $q$ forget part of the state, for instance a subtree. Suppose that whenever $q(s)=q(t)$,

1. $O(s)=O(t)$, and
2. for each request $a$, the sets $\{q(u):s\xrightarrow{a}u\}$ and $\{q(v):t\xrightarrow{a}v\}$ coincide.

Here transition labels include any outcomes observable for the chosen property. Define a quotient edge by the existence of a concrete edge with those projected endpoints. Then the original and quotient systems have identical reachable judgments for every request-length bound from corresponding initial states.

**Proof.** Every original path projects edge by edge. Conversely, start from the specified original initial state. Each next quotient edge has a witnessing representative. Condition 2 supplies an edge from the current representative into the same next class. Induction lifts the whole path at identical length. Condition 1 transfers the endpoint judgment in both directions. The second condition must hold for every representative reached during lifting. Disjointness from a list of syntactic prefixes alone does not prove it. $\square$

**L3. Path-depth contraction for selector observations.** Let $L_1,\ldots,L_t$ be the fixed selector languages. For prefix $u$ define the vector of residual languages

$$
\mathcal R(u)=(\{z:uz\in L_i\})_{i=1}^t.
$$

If $\mathcal R(u)=\mathcal R(uv)$ for a nonempty word $v$, replacing $uvz$ by $uz$ preserves membership in every $L_i$ for every suffix $z$. If there are $r$ reachable residual vectors, every vector has a representative of depth at most $r-1$.

**Proof.** The first assertion is evaluation of the two residuals at $z$. Equal residuals remain equal after appending the same component. A shortest representative of length at least $r$ has at least $r+1$ prefixes, including the empty prefix. Two prefixes have equal residual vectors. Removing the intervening word preserves the final vector and contradicts minimality. Finiteness follows by representing each pattern by positions between its segments. Ordinary segments advance one position on a matching component. A recursive segment may advance without input or consume a component and stay at its position. Subpath uses a final recursive segment. Literals use singleton tests. A finite tuple of sets of positions determines all the residuals. $\square$

The exact maximal depth of shortest representatives for these vectors is

$$
D_{\rm sel}=\max_{R\in\mathrm{im}(\mathcal R)}
             \min_{\mathcal R(u)=R}|u|.
$$

This quantity bounds representatives of *selector observations*. A concrete observer may distinguish two names having the same residual, or two directories may contain different entries. Applying L3 to machine states requires a joint representation preserving those distinctions and satisfying both conditions of L2. L3 alone gives no contraction of a fixed filesystem.

### 5.3 T1. Conditional small-scope completeness

**Statement.** Fix the input snapshot, program, observation family and initial observer. Suppose a quotient satisfying L2 has $N\ge 1$ reachable states, including the initial state. Suppose also that each quotient state and transition needed for the observations has a representation using paths of depth at most $D$, with consistent lifting of names along a run. Under these hypotheses every reachable endpoint judgment has a representation of depth at most $D$ and a realizing run of length at most $N-1$. This is a bound on representations. A bound on actual concrete operand depths additionally requires lifting to preserve that bound.

**Proof.** Choose a shortest quotient path to a state satisfying the judgment. If a state repeats, remove the portion between its occurrences. The suffix starts at the same quotient state and ends with the same judgment, contradicting minimality. A simple path visits at most $N$ states. The representation hypothesis supplies the depth bound. L2 lifts the path to the fixed input at the same length and projects every concrete path back. This proves both directions. L1 is optional for this argument. L3 can discharge the selector part of the representation hypothesis only. $\square$

For a nonempty set $\mathcal J$ of reachable judgments, the exact common stabilization horizon for this observation family is

$$
K(\mathcal J)=
\max_{j\in\mathcal J}
\min\{|\rho|:j\in O(\mathrm{last}(\rho))\}.
$$

Take $K=0$ for an empty set. The maximum exists under T1 even for infinitely many judgments, since the possible minima belong to a finite set of integers. Every judgment has appeared by $K$, and any smaller nonnegative bound misses one when $K>0$. This is a characterization in terms of the transition system. It need not be computable from the policy syntax.

| Property | Consequence under T1 |
| --- | --- |
| P1 | With a history bit included in the $N$ states, $N-1$ steps suffice. If observations are instead attached to edges of an $N$-state quotient, reaching the source can take $N-1$ steps and executing the edge costs one more. |
| P2 | For equality of the two unbounded reachable sets, both have stabilized by $\max(N_1-1,N_2-1)$ with endpoint observers. Equality at that horizon alone cannot establish equality at each smaller bound. |
| P3 | The $N-1$ bound applies when the host comparison at each admissible stop is an endpoint observation. Counting teardown as a separate transition would require including its states and cost. |

**Tightness and limits.** A directed chain of $N$ states with a judgment true only at the last state attains $N-1$. An additional distinguished self-loop there attains the edge bound $N$. Both examples are deterministic. Even a single fixed endpoint predicate can require arbitrarily many steps in a family of finite systems. Consider the states $0,\ldots,n$, initially $n$, with the sole step decreasing a positive integer by one and the predicate “the state is zero.” The shortest length is exactly $n$ by induction. This is a lower bound for the abstract class, with no claim that a particular compiler implements the chain.

There is a related elementary restriction on ordinary tree construction. Start with a root alone and allow one fresh leaf to be added at an existing directory per step. A single positive observation asking for a path of depth $n$ requires at least $n$ steps because height increases by at most one. It requires at most $n$ steps by adding the successive prefixes. This establishes tightness for that positive observation only. It cannot establish the minimum length of a policy violation.

Consequently **neither three nor four follows as a universal cutoff from these assumptions**. The examples of short runs in any finite catalogue can supply upper bounds for their own endpoints. Tightness for a whole class would require an upper bound for every relevant shortest run and a member attaining it. A theorem for a narrower operational semantics would need an additional invariant bounding the distinguishable states or a separate shortening argument. No such invariant follows from finite syntax, finite snapshots or bounded link expansion.

## 6. Scope of the results

* Execution is sequential and single-process. A state and request determine the outcome. There is no external mutation between steps. The process state includes anything on which future observations depend.
* Each snapshot is finite. There is no uniform bound here on its size, the number of future snapshots, fresh identifiers, name lengths, data values or path depths. The underlying directory graph is acyclic and has no directory hardlinks.
* Name equivalence and stored-case selection are fixed per directory for a run. Link expansion is bounded per request. Names, object identities and namespace locations are separate semantic domains.
* Rule presentations are finite. Recursive patterns and subpaths can denote infinite sets. The selector lemma applies to the grammar in Section 2. Arbitrary context predicates need their own preservation proof.
* Initial preparation, the observation domain and the host interpretation at termination are fixed before comparing implementations. A missing interpretation, unsupported input or unknown result is a limit on the claim.
* The unconditional results concern the source language and the abstract proof rules. Applying T1 to an implementation requires a justified transition relation, observation adequacy, a finite quotient and a depth-preserving representation for the intended claim. No kernel execution or implementation-level equivalence is asserted here.
