# A Strong Completeness Proof for Reynolds’ Ockhamist Branching-Time Logic

**December 10, 2026 · R291**

*Lean 4 formalization*

## Abstract

In 2003, Mark Reynolds proposed an axiomatization of Prior’s Ockhamist branching-time logic with instant-based atomic propositions under the semantics of all maximal histories. Although a completeness proof was outlined, a full proof has remained unavailable in the published literature, and the problem has continued to be regarded as open.

We present a completeness proof for Reynolds’ original system. Our approach uses saturated bundled models, compact spaces of complete modal types, and the Baire category theorem. The central result is a zero-segment theorem for cyclic components of the colour structure, from which we obtain a full representation theorem preserving complete types and their exact modal accessibility images.

The construction also yields strong completeness and semantic compactness.

Both formula-wise and arbitrary-premise local completeness have been formalized in Lean 4. The formalization includes the completeness of Reynolds’ bundled base system, the construction of saturated bundled models, the zero-segment theorem, the full representation construction, and soundness for the original deductive system.

## Formalization Status

**Lean status: the Checkpoint 20 formula-wise theorem is preserved; strong completeness and semantic compactness are now formalized separately.**

The original formula-wise theorem is:

```lean
Ockhamist.Native.full_iff.{u}
  (a : Ockhamist.Native.Fm) :
  Native.R a ↔ FullValid.{u} a.tr
```

The direct native-semantics completeness theorem is:

```lean
Ockhamist.Native.original_full_completeness
```

The completeness of the original bundled base system is also proved internally:

```lean
Ockhamist.Native.bundled_complete
```

 The formalization encodes Reynolds’ original syntax, axioms, finite limit-closure scheme, and theorem-level irreflexivity rule.

| Result | Natural-language argument | Lean 4 |
|---|---|---|
| Bundled completeness | Established in the literature | Formalized |
| Saturated source construction | Proved | Formalized |
| Zero-segment theorem | Proved | Formalized |
| Full representation | Proved | Formalized |
| Full soundness | Established in the literature | Formalized |
| Full completeness for individual formulas | Proved | Formalized |
| Strong completeness for arbitrary premise sets | Corollary of the construction | Formalized |
| Semantic compactness | Corollary of the construction | Formalized |

See [VERIFY.md](VERIFY.md) for the verification procedure and axiom audit. The new endpoints are [actual_compactness](Ockhamist/StrongCompactness.lean), [original_strong_completeness](Ockhamist/StrongCompleteness.lean), and [consistent_iff_actually_satisfiable](Ockhamist/StrongConsequences.lean). A [one-page proof in Chinese](docs/strong-completeness.zh.md) records the quantifiers. Run `sh verify-strong.sh` for the clean build and kernel replays.

## 1. Introduction

Ockhamist branching-time logic (OBTL), introduced by Prior (1967), provides a framework for reasoning about temporal truth and historical necessity in the presence of an open future. Formulas are evaluated at instant-history pairs: temporal operators quantify over earlier or later instants along a given history, while historical modalities quantify over histories passing through the current instant.

A fundamental distinction in OBTL is that between *bundled* and *full* semantics. In bundled semantics, historical modalities quantify over a designated family of maximal chains covering the underlying temporal structure. In full semantics, they quantify over all maximal chains.

The difference gives rise to the problem of *emergent histories*: a designated family may cover every instant of a branching-time structure while omitting some of its maximal chains. Simply adding these histories may change the truth values of formulas.

The logical significance of this phenomenon was already investigated by Burgess and Nishimura in the late 1970s. Zanardo (1985) established a finite axiomatization of bundled Ockhamist validity. However, the corresponding problem for full Ockhamist validity remained unresolved. Zanardo, Barcellan, and Reynolds (1999) subsequently established the non-definability of complete bundled trees within the class of bundled trees.

In *An Axiomatization of Prior’s Ockhamist Logic of Historical Necessity*, Reynolds (2003) proposed a system for full Ockhamist validity by extending a bundled system with an infinite scheme of limit-closure axioms. He outlined a completeness proof and announced:

> A full version of the proof (of over 100 pages) is in preparation.
>
> — Reynolds (2003, p. 356)

The announced full proof does not appear to have been published. Rumberg and Zanardo (2019) continued to identify the explicit axiomatization of full Ockhamist validity as an open problem. The 2024 revision of the [Stanford Encyclopedia of Philosophy entry on Temporal Logic](https://plato.stanford.edu/entries/logic-temporal/#OckBraTimTemLog) states:

> The full proof, however, has never appeared in print, and so the problem appears to be still open.

Relevant decidability results for branching-time logic had already been obtained by Burgess (1980) and Gurevich and Shelah (1985).

The present work addresses Reynolds’ completeness problem through an alternative proof. Rather than imposing syntactic restrictions during the construction of a bundled model, we start with a saturated bundled model satisfying every theorem of Reynolds’ system and investigate the topology and order structure of its complete modal types.

The resulting representation theorem accounts for all actual maximal histories and preserves truth in the entire original language. Consequently, the argument establishes not only completeness for validity but also strong completeness and semantic compactness.

We provide Lean 4 formalizations of both formula-wise completeness and strong local completeness. The formal development encodes Reynolds’ original Hilbert system, including its theorem-level irreflexivity rule and all finite limit-closure instances.

The completeness of the bundled base system is itself proved within Lean, rather than supplied as an external assumption. The final theorem concerns genuine full Ockhamist semantics, with historical modalities ranging over all actual maximal chains.

## 2. Main Results

### 2.1. Language and semantics

We consider Reynolds’ original propositional Ockhamist language

```math
\varphi ::= p
\mid \neg\varphi
\mid (\varphi\land\varphi)
\mid G\varphi
\mid H\varphi
\mid \Box\varphi,
```

where $G$ and $H$ quantify over the strict future and strict past of the current history, respectively, and $\Box$ expresses historical necessity.

The existential modalities are defined by duality:

```math
F\varphi:=\neg G\neg\varphi,
```

```math
P\varphi:=\neg H\neg\varphi,
```

```math
\Diamond\varphi:=\neg\Box\neg\varphi.
```

The underlying temporal structures are strict partial orders satisfying past linearity and the common-past condition. Histories are maximal chains, and atomic propositions are instant-based.

More precisely, a bundled model consists of a temporal tree $(T,<)$, a covering family $\mathcal B$ of actual maximal chains, and a valuation $V$ assigning truth sets to propositional atoms.

Let

```math
\mathrm{Hist}(T)
```

denote the collection of all maximal chains of $T$. A bundled model satisfies

```math
\mathcal B\subseteq\mathrm{Hist}(T),\qquad\bigcup\mathcal B=T.
```

A model is full if

```math
\mathcal B=\mathrm{Hist}(T).
```

At an evaluation pair $(t,h)$, the principal semantic clauses are

```math
M,t,h\models p\quad\Longleftrightarrow\quad t\in V(p),
```

```math
M,t,h\models F\varphi\quad\Longleftrightarrow\quad\exists s\in h\;(t<s\land M,s,h\models\varphi),
```

```math
M,t,h\models P\varphi\quad\Longleftrightarrow\quad\exists s\in h\;(s<t\land M,s,h\models\varphi),
```

and

```math
M,t,h\models\Box\varphi\quad\Longleftrightarrow\quad\forall k\in\mathcal B\;(t\in k\Rightarrow M,t,k\models\varphi).
```

In full models, the final quantifier ranges over all actual maximal histories through $t$.

No restriction to discrete time, finite branching, or histories of a prescribed order type is imposed.

### 2.2. Reynolds’ deductive system

Let $B$ denote Reynolds’ bundled system and

```math
R=B+\{\mathrm{LC}_n:n\geq 1\}
```

his proposed system for full Ockhamist validity, retaining the original irreflexivity rule.

Writing

```math
G^{\leq}\varphi:=\varphi\land G\varphi,
```

the limit-closure scheme is

```math
\begin{aligned}
&\Box G^{\leq}
\bigwedge_{j<n}
(\Diamond\alpha_j\to
\Diamond F\Diamond\alpha_{j+1})\\
&\qquad\to
\Diamond G^{\leq}
\bigwedge_{j<n}
(\Diamond\alpha_j\to
F\Diamond\alpha_{j+1}),
\end{aligned}
```

where the indices are taken modulo $n$.

The original scheme includes every positive finite cycle length and permits repeated parameters. The single-position instance is equivalent, by Boolean idempotence, to the two-position instance with repeated parameters.

The original theorem-level irreflexivity rule is

```math
\frac{(p\land H\neg p)\to\varphi}{\varphi}\qquad p\notin\mathrm{At}(\varphi).
```

The rule applies to theorems, not to arbitrary open assumptions.

No infinitary inference rule or unrestricted substitution rule is added.

### 2.3. Strong completeness

**Theorem (Strong Completeness).** For every set $\Gamma$ of formulas in the original countable Ockhamist language and every formula $\varphi$,

```math
\Gamma\models_{\mathrm{full}}\varphi\quad\Longleftrightarrow\quad\Gamma\vdash_R\varphi,
```

where local derivability is defined by

```math
\Gamma\vdash_R\varphi\quad\Longleftrightarrow\quad\exists\Gamma_0\subseteq_{\mathrm{fin}}\Gamma\quad R\vdash\left(\bigwedge\Gamma_0\right)\to\varphi.
```

Equivalently, every finitely $R$-consistent set of formulas is satisfiable at an instant-history pair in a full Ockhamist model.

### 2.4. Completeness for validity

**Corollary.** For every original-language formula $\varphi$,

```math
R\vdash\varphi
\quad\Longleftrightarrow\quad
\models_{\mathrm{full}}\varphi.
```

This is the formula-wise completeness theorem proposed by Reynolds (2003) and is formalized in Lean 4.

### 2.5. Semantic compactness

**Corollary.** A set of formulas is satisfiable under full Ockhamist semantics if and only if each of its finite subsets is satisfiable under full Ockhamist semantics.

Although Reynolds’ limit-closure scheme contains instances of arbitrarily large finite length, the proof system remains finitary. No infinitary inference rules are required for strong completeness.

## 3. Proof Strategy

### 3.1. Relation to Reynolds’ original proof sketch

Reynolds (2003, Section 7, pp. 364–368) outlined a completeness proof based on irreflexive maximal consistent sets, Kamp-style structures, finite hues and colours, a syntactic technique called *banning*, a matching-ends lemma (Lemma 5), and transfinite grafting.

A hue records the formulas satisfied at an instant-history pair within a suitable finite formula closure. A colour records the collection of hues available at an instant.

Since these objects are finite, individual hues and colours can be described by formulas of the original language.

The banning construction imposes syntactic restrictions on the future occurrence of colours and colour configurations. Its purpose is to control the behaviour of emergent histories during the construction of a bundled model.

The matching-ends lemma then provides a designated history whose initial segment matches the eventual colour behaviour of a given emergent history. The remaining part of the corresponding temporal structure can subsequently be copied and grafted onto the emergent history.

The published outline leaves substantial details of the banning construction, the matching-ends lemma, and the transfinite completion argument unproved.

Our proof does not use the banning construction or assume the matching-ends lemma. Instead, it proceeds through a topological analysis of complete modal types and a zero-segment theorem established using the Baire category theorem and Reynolds’ original limit-closure axioms.

### 3.2. Saturated bundled models and compact type spaces

Using bundled completeness, first-order compactness, and saturation, we obtain a bundled model realizing a given finitely $R$-consistent set of formulas and globally satisfying every theorem of $R$.

Let $S$ be the space of all complete modal types realized in this model, equipped with the formula topology generated by the clopen sets

```math
\widehat{\alpha}
=
\{s\in S:\alpha\in s\}.
```

The space $S$ is compact, zero-dimensional, and metrizable.

Saturation ensures that the complete type of an evaluation pair determines the exact sets of complete types accessible through the strict future, strict past, and historical modalities.

For each $s\in S$, write

```math
F(s),\qquad P(s),\qquad C(s)
```

for these three complete-type images.

In particular, the strict temporal type relation $\rho$ satisfies

```math
s\rho t
\quad\Longleftrightarrow\quad
t\in F(s)
\quad\Longleftrightarrow\quad
\forall\alpha\in t\;(F\alpha\in s).
```

The relation $\rho$ is transitive, and the strict past relation is its converse. The relation induced by historical accessibility is an equivalence relation.

The latter gives rise to the compact colour space

```math
X=S/C.
```

Unlike Reynolds’ finite colours, the elements of $X$ need not be individually definable by finite formulas. Nevertheless, clopen subsets of $X$ admit finite descriptions in the original language.

The condensation of the colour reachability relation yields a compact tree-ordered space $Y$. Its cyclic nodes provide the setting for the central intermediate result.

### 3.3. The Zero-Segment Theorem

Let $D$ be a cyclic condensation node and $I(D)$ the set of temporal components intersecting $D$.

For each $i\in I(D)$, write $L_i^D$ for the segment of the temporal component $L_i$ lying in $D$, and $K_i^D$ for its initial strongly connected component.

The component $K_i^D$ contains exactly one complete type of each colour in $D$, and every type in $K_i^D$ is reflexive with respect to the strict temporal type relation.

**Theorem (Zero-Segment Theorem).** Every cyclic condensation node $D$ admits a temporal component $i\in I(D)$ such that

```math
L_i^D=K_i^D.
```

Thus, there is a temporal component whose entire $D$-segment consists of its initial strongly connected component.

We call such a segment a *zero segment*.

The existence of a zero segment does not require the corresponding history to terminate within $D$. Its temporal component may also contain types belonging to strictly later condensation nodes.

For each formula $\alpha$, define the closed defect set

```math
B_\alpha(D)=
\left\{
i\in I(D):
\begin{array}{l}
L_i^D\cap\widehat{\alpha}\neq\varnothing,\\
L_i^D\cap\widehat{\neg F\alpha}\neq\varnothing
\end{array}
\right\}.
```

The non-zero segments are precisely those belonging to at least one defect set:

```math
\{i\in I(D):L_i^D\neq K_i^D\}
=
\bigcup_{\alpha}B_\alpha(D).
```

Suppose that no zero segment exists. Then

```math
I(D)=\bigcup_\alpha B_\alpha(D).
```

Since $I(D)$ is a nonempty compact parameter space and the original language is countable, the Baire category theorem implies that some defect set has nonempty relative interior.

The key observation is that such an interior gives rise to a finite formula of the original language,

```math
a_{V,\alpha}
:=
\Diamond F(\chi_V\land\alpha),
```

which defines $D$ relative to its future colour cone.

Here $V$ is a clopen region of the temporal-component parameter space satisfying

```math
\varnothing\neq V\cap I(D)
\subseteq B_\alpha(D),
```

and $\chi_V$ is a formula describing membership in $V$. Its truth value is constant along a given history.

The formula $a_{V,\alpha}$ holds throughout $D$ and fails at every colour belonging to a strictly later condensation node.

Consequently,

```math
\mathrm{Int}_{I(D)} B_\alpha(D)
\neq\varnothing
\quad\Longrightarrow\quad
D\text{ is relatively open in its future cone}.
```

Reynolds’ finite limit-closure axioms can then be applied to clopen regions of $D$. Saturation yields a single history exhibiting the required recurrence properties throughout $D$, establishing the existence of a zero segment and contradicting the initial assumption.

The central argument is therefore

```math
\begin{aligned}
\text{Absence of zero segments}
&\Longrightarrow
\text{a countable closed defect cover}\\
&\Longrightarrow
\text{a defect set with nonempty interior}\\
&\Longrightarrow
\text{relative finite definability}\\
&\Longrightarrow
\text{existence of a zero segment}.
\end{aligned}
```

This connects Reynolds’ finite modal axioms with the topology of an infinite space of complete types.

### 3.4. The Full Representation Theorem

**Theorem (Full Representation).** Every legal three-domain saturated bundled model satisfying the zero-segment condition at every cyclic condensation node admits a full Ockhamist representation preserving its complete realized types and exact modal accessibility images.

The construction first handles repeated extensions within individual cyclic components. This produces local completion blocks whose maximal histories either already admit the required type labellings or lead to strictly later condensation nodes.

In particular, the construction distinguishes infinite repetitions within a single cyclic node from transitions to strictly higher nodes.

A zero-segment witness terminating within the current node provides the labels for infinite repetitions of that node. If the witness continues beyond the current node, a suitable strict temporal cut supplies the remaining types.

The resulting local blocks have two essential properties:

- Their accepted histories realize the required current-history types at every point.
- Their remaining histories admit extensions at strictly higher cyclic condensation nodes.

These blocks are then assembled by a transfinite construction. At limit stages, the receiving node is determined by the supremum of the preceding condensation nodes.

The countable topological basis and closed order structure ensure that no strictly increasing sequence of condensation nodes can persist through $\omega_1$.

Every actual maximal history in the resulting tree is accounted for, including histories emerging during the construction.

In particular, the full representation preserves precisely the three complete-type images associated with strict future, strict past, and historical accessibility.

For a point-history pair with label $s$, the set of labels occurring in its strict future is exactly $F(s)$, the set occurring in its strict past is exactly $P(s)$, and the set occurring on all maximal histories through its current point is exactly $C(s)$.

A truth lemma for the entire original language follows by structural induction.

The construction preserves every original designated evaluation pair and all its original-language truths, not merely the truth of formulas in a prescribed finite closure.

### 3.5. From full representation to strong completeness

The saturated source construction applies to arbitrary finitely $R$-consistent sets of formulas.

Let $\Gamma$ be such a set. There exists a legal three-domain saturated bundled model $M$ and an evaluation pair $(t,h)$ such that

```math
M,t,h\models\Gamma,
```

and every theorem of $R$ holds at every designated evaluation pair of $M$.

The zero-segment theorem applies to this model, and the full representation theorem produces a full model $M^{\ast}$ with a corresponding evaluation pair $(t^{\ast},h^{\ast})$ satisfying

```math
M,t,h\models\alpha
\quad\Longleftrightarrow\quad
M^{\ast},t^{\ast},h^{\ast}\models\alpha
```

for every original-language formula $\alpha$.

In particular,

```math
M^{\ast},t^{\ast},h^{\ast}\models\Gamma.
```

Hence every finitely $R$-consistent set is satisfiable under full Ockhamist semantics.

Now suppose that

```math
\Gamma\models_{\mathrm{full}}\varphi
```

but

```math
\Gamma\nvdash_R\varphi.
```

By the definition of local derivability, $\Gamma\cup\{\neg\varphi\}$ is finitely $R$-consistent. It therefore has a full Ockhamist model, contradicting the assumed semantic consequence.

Soundness gives the converse implication.

This establishes strong completeness. Semantic compactness follows immediately.

The argument uses the full representation theorem and the arbitrary-premise-set form of the saturated source construction. It is not an inference from formula-wise completeness alone.

## 4. Comparison with Reynolds (2003)

The two approaches share the general ideas of colours, emergent histories, and transfinite model construction. Their principal intermediate results and mathematical techniques, however, differ substantially.

| Feature | Reynolds (2003) | Present proof |
|---|---|---|
| Starting point | Syntactically constructed chronicle | Saturated bundled model |
| Types | Finite hues | Complete modal types |
| Colours | Finite sets of hues | Compact quotient space |
| Main technique | Syntactic banning | Topological and model-theoretic reasoning |
| Treatment of IRR | Direct use in the syntactic construction | Used through the original bundled calculus and source construction |
| Central lemma | Matching-ends lemma | Zero-segment theorem |
| First-order saturation | Not employed in the published outline | Essential |
| Topological compactness | Not employed in the published outline | Essential |
| Baire category theorem | Not employed | Essential |
| SCC condensation | Not central to the published outline | Central |
| Model completion | Transfinite grafting | Local completion and transfinite assembly |
| Termination | Growth of initial segments in the original countable structure | Strict growth in the condensation order |
| Truth preservation | Finite formula closure | Entire original language |
| Completeness | Validity completeness claimed | Validity completeness and strong completeness |
| Semantic compactness | Not established by the published outline | Corollary |
| Machine verification | No machine-checked proof presented | Lean 4 formalization of formula-wise and strong local completeness |

At the level of proof architecture,

```math
\begin{aligned}
\text{Reynolds:}\quad&
\text{Banning}
\leadsto
\text{Matching ends}
\leadsto
\text{Full model},\\[4pt]
\text{Present proof:}\quad&
\text{Baire category and LC}
\leadsto
\text{Zero segments}
\leadsto
\text{Full model}.
\end{aligned}
```

The zero-segment theorem concerns different mathematical objects from Reynolds’ matching-ends lemma. The latter concerns matching cofinal colour behaviour between historical initial segments, whereas the former concerns the internal structure of temporal components at cyclic condensation nodes.

No direct implication between the two results is claimed.

The present work is therefore an alternative completeness proof for Reynolds’ original system rather than a reconstruction of his published proof outline.

## 5. Scope

The result concerns a specific version of Ockhamist branching-time logic and should be distinguished from several related axiomatization problems.

| Logic or problem | Previous results | Scope of this work |
|---|---|---|
| Bundled Ockhamist logic | Zanardo (1985); Reynolds (2002, 2003) | Used as a starting point and formalized |
| Full Ockhamist logic with instant-based atoms in Reynolds’ original language | Reynolds (2003), proposed system and proof outline | **Main result** |
| Full Ockhamist logic with history-dependent atomic valuations | More general valuation semantics | Not addressed |
| Ockhamist logic with Since and Until | Different expressive setting | Not addressed |
| Full computation tree logic (CTL\*) | Reynolds (2001) | Distinct completeness problem |
| CTL\* with past (PCTL\*) | Reynolds (2005) | Distinct completeness problem |
| Elimination of the irreflexivity rule | Additional proof-theoretic question | Not addressed |
| Finite axiomatizability of the full system | Additional proof-theoretic question | Not addressed |

Here, *full* refers to quantification over all maximal histories of a temporal tree, rather than to the expressive distinction between CTL and CTL\*.

The completeness results for CTL\* and PCTL\* do not directly settle the problem considered here, since their standard computation-tree semantics imposes different conditions on temporal histories.

Our result concerns general branching-time structures, instant-based valuations, and Reynolds’ original deductive system.

## 6. Historical Context

| Year | Development |
|---|---|
| 1967 | Prior introduces Ockhamist branching-time logic in *Past, Present and Future*. |
| Late 1970s | Burgess and Nishimura investigate branching-time validity and the significance of emergent histories. |
| 1980 | Burgess establishes decidability results for branching time. |
| 1985 | Zanardo establishes a finite axiomatization of bundled Ockhamist validity. Gurevich and Shelah investigate the decision problem for branching-time logic. |
| 1999 | Zanardo, Barcellan, and Reynolds establish the non-definability of complete bundled trees within the class of bundled trees. |
| 2001 | Reynolds establishes completeness for CTL\*. |
| 2002 | Reynolds develops axiomatic systems for branching time in *Axioms for Branching Time*. |
| 2003 | Reynolds proposes an axiomatization of full Ockhamist validity using limit-closure axioms and outlines a completeness proof. |
| 2005 | Reynolds establishes completeness for PCTL\*. |
| 2018–2019 | Rumberg and Zanardo continue to identify the explicit axiomatization of full Ockhamist validity as an open problem. |
| 2024 | The revised SEP entry on temporal logic describes Reynolds’ completeness problem as apparently open. |
| December 10, 2026 | R291 presents an alternative completeness proof based on saturated models, compact type spaces, zero segments, and full representation. |
| Lean development, Checkpoint 20 | Formula-wise completeness for Reynolds’ original system is formalized, including the bundled completeness theorem and direct native full semantics. |

## 7. Lean 4 Formalization

### 7.1. Main formalized theorems

The Lean development proves completeness both for individual formulas and for arbitrary sets of local premises in Reynolds’ original Ockhamist calculus.

The principal theorem is

```lean
Ockhamist.Native.full_iff.{u}
  (a : Ockhamist.Native.Fm) :
  Native.R a ↔ FullValid.{u} a.tr
```

The direct native-semantics acceptance theorem is

```lean
Ockhamist.Native.original_full_completeness
```

The bundled completeness theorem is

```lean
Ockhamist.Native.bundled_complete
```

The final endpoint does not take bundled completeness, a saturated source, the zero-segment theorem, or a full representation theorem as an external mathematical hypothesis.

Both the soundness and completeness directions are established.

### 7.2. Fidelity to the original calculus

The formalization directly encodes the primitive syntax and Hilbert calculus presented in Reynolds (2003).

The native language has propositional atoms, negation, conjunction, and the three universal modalities $G$, $H$, and $\Box$. The existential modalities are defined by duality.

This avoids assuming syntactic interderivability between independently presented calculi with different primitive operators.

The development preserves the following features:

- Instant-based atomic valuations.
- Strict future and past modalities.
- Past-linear temporal trees with a common-past condition.
- Histories defined as actual maximal chains.
- Historical necessity quantified over all actual maximal histories in full models.
- The original finite limit-closure scheme for every positive cycle length.
- Permission to repeat LC parameters.
- The original theorem-level irreflexivity rule and its freshness condition.
- The original restrictions on substitution and necessitation.

No new object-language axiom or inference rule is introduced.

### 7.3. Genuine full semantics

The distinction between a history and a designated history is maintained throughout the formal development.

A history is a maximal chain of the underlying strict temporal order. A designated history is an actual history selected by a covering bundle.

In bundled semantics, historical modalities range over designated histories only.

In full semantics, they range over the subtype of all actual extensional maximal chains.

Full semantics is therefore not defined in terms of a selected collection of branches, an enumeration of constructed histories, or a designated covering family.

The representation construction proves that every actual maximal history of the final tree admits the required type labelling. The truth lemma consequently applies to the genuine full model.

### 7.4. Formalized proof components

The development includes the following mathematical constructions:

| Component | Formalized content |
|---|---|
| Original bundled calculus | Named canonical theories, fresh-atom IRR, temporal witnesses, and coherent bundled tree unravelling |
| Saturated source construction | Two-sorted first-order translation, ultrafilter construction, ultraproducts, Łoś’s theorem, and saturation |
| Complete-type structure | Exact F/P/C images, temporal components, colour reachability, and condensation nodes |
| Compact parameter spaces | Formula-coordinate compactness, closed defect sets, and the compact-block argument |
| Zero-segment theorem | Finite guards, original LC instances, compactness, and recurrence within cyclic nodes |
| Relative temporal structures | Actual cuts, initial kernels, cyclic receivers, and coherent prefix labels |
| Local completion | Finite restarts, infinite pure restart histories, strict-cut extensions, and accepted histories |
| Global completion | Well-ordered exit addresses, limit receivers, and classification of all actual maximal histories |
| Full representation | Exact temporal and historical type images, preservation of old evaluation pairs, and the full truth lemma |
| Full soundness | All original axioms, finite LC instances, necessitation, MP, and theorem-level IRR |
| Final native endpoint | Unconditional formula-wise soundness and completeness for Reynolds’ original calculus |

The compactness argument used to obtain the Baire-type avoidance conclusion is formalized directly through nested nonempty compact blocks. No Baire category principle or zero-segment existence principle is introduced as an additional axiom.

The address construction represents well-ordered compatible exit sequences within a set-sized structure. It does not rely on an assumed ordinal traversal or an unproved classification of maximal histories.

### 7.5. Foundations and dependencies

The project uses Lean 4 with Std, pinned to

```text
v4.33.0-rc1
```

The development does not require a mathlib dependency, an external prover, additional mathematical axioms, or admitted lemmas.

Standard classical Lean foundations, including classical choice, propositional extensionality, and quotient soundness, are permitted.

The distinction between the axioms of Reynolds’ object-language calculus and the foundational axioms of Lean is maintained throughout.

The audit reports the actual foundational dependencies of the final declarations.

### 7.6. Principal files

| File | Contents |
|---|---|
| `Ockhamist/Native.lean` | Reynolds’ original syntax, axioms, and inference rules |
| `Ockhamist/Semantics.lean` | Temporal trees, valuations, actual maximal histories, and semantics |
| `Ockhamist/Complete.lean` | Final completeness and soundness endpoints |
| `Audit.lean` | Axiom dependency audit |
| `VERIFY.md` | Verification procedure and acceptance criteria |
| `Ockhamist/StrongCompactness.lean`, `StrongCompleteness.lean`, `StrongConsequences.lean` | Arbitrary local premises, compactness and rule regressions |

### 7.7. Scope of the formalization

Checkpoint 20 established formula-wise full completeness; it did not contain a Lean statement for an arbitrary set of premises. The extension formalizes §3.5 as a separate result. For any predicate `Γ : Fm → Prop` and original formula `a`, the new theorem is

```lean
Ockhamist.Native.original_strong_completeness (Γ : Fm → Prop) (a : Fm) :
  FromPremises Γ a ↔ LocalEntails.{u} Γ a
```

On the left, a finite list L of formulas of Γ is selected and the original calculus proves (∧L) → a with **no open hypotheses**. On the right, the premises and conclusion share the same moment **and** the same actual maximal history. No closure of Γ under necessitation or IRR is required. The satisfiability theorem `actual_compactness` equates joint realization with realization of every finite subtheory. Both the models of finite premise sets used as factors (not necessarily finite trees) and the full model obtained by reconstruction use moment types in the same arbitrary Lean universe.

## 8. Reproduction

With the pinned Lean toolchain installed and available on PATH, run:

```bash
lake build
lake env lean --trust=0 Audit.lean
```

The audit reports the actual axiom dependencies of the principal theorem declarations.

No network access or mathlib download is required once the pinned toolchain is available.

See [VERIFY.md](VERIFY.md) for the detailed verification instructions and acceptance criteria.

## 9. Development History

The formal development proceeded through twenty checkpoints, beginning with the local R291 guard and compactness arguments and progressing through the construction of saturated bundled models, the zero-segment theorem, the transfinite full representation, and the native Hilbert calculus.

| Checkpoints | Main developments |
|---|---|
| 1–5 | From conditional local zero-segment arguments to the concrete zero-segment theorem on saturated sources |
| 6–8 | Original calculus, two-sorted first-order translation, ultraproducts, and saturated source construction |
| 9–12 | Actual maximal-history classification, cyclic receivers, relative temporal structures, and local completion blocks |
| 13–15 | Local type labellings, transfinite address construction, full representation, and truth preservation |
| 16–17 | Full soundness and direct treatment of Reynolds’ original primitive syntax and calculus |
| 18–19 | Internal proof of bundled completeness and unconditional formula-wise full completeness |
| 20 | Direct native-semantics acceptance theorem |

The strong-completeness extension is separate from the twenty original checkpoints; its proof and tests are listed above.

Statements concerning assumptions, incomplete constructions, or outstanding obligations in earlier checkpoints describe historical versions of the development, not the current formula-wise acceptance status.

## References

- Burgess, J. P. (1978). The unreal future. *Theoria*, 44, 157–179.

- Burgess, J. P. (1980). Decidability for branching time. *Studia Logica*, 39, 203–218.

- Goranko, V., and Rumberg, A. (2024). [Temporal Logic](https://plato.stanford.edu/entries/logic-temporal/). *The Stanford Encyclopedia of Philosophy*, Section 5.3.

- Gurevich, Y., and Shelah, S. (1985). The decision problem for branching time logic. *Journal of Symbolic Logic*, 50, 668–681.

- Nishimura, H. (1979). Is the semantics of branching structures adequate for non-metric Ockhamist tense logics? *Journal of Philosophical Logic*, 8, 477–478.

- Prior, A. N. (1967). *Past, Present and Future*. Oxford University Press.

- Reynolds, M. (2001). An axiomatization of full computation tree logic. *Journal of Symbolic Logic*, 66, 1011–1057.

- Reynolds, M. (2002). [Axioms for branching time](https://doi.org/10.1093/logcom/12.4.679). *Journal of Logic and Computation*, 12, 679–697.

- Reynolds, M. (2003). [An axiomatization of Prior’s Ockhamist logic of historical necessity](https://ceur-ws.org/Vol-86/17-Reynolds.ps). *Advances in Modal Logic*, 4, 355–370.

- Reynolds, M. (2005). An axiomatization of PCTL*. *Information and Computation*, 201, 72–119.

- Rumberg, A., and Zanardo, A. (2019). [First-order definability of transition structures](https://doi.org/10.1007/s10849-018-9276-4). *Journal of Logic, Language and Information*, 28, 459–488. Published online in 2018.

- Zanardo, A. (1985). A finite axiomatization of the set of strongly valid Ockhamist formulas. *Journal of Philosophical Logic*, 14, 447–468.

- Zanardo, A., Barcellan, B., and Reynolds, M. (1999). [Non-definability of the class of complete bundled trees](https://doi.org/10.1093/jigpal/7.1.125). *Logic Journal of the IGPL*, 7, 125–136.

- [Reynolds’ Axiomatic System for OBTL](https://plato.stanford.edu/entries/logic-temporal/obtl.html). Supplement to *Temporal Logic*, Stanford Encyclopedia of Philosophy.




