# Full Ockhamist • private Lean 4 development

**Current acceptance status (checkpoint 20).** The assumption-free endpoint is
`Ockhamist.Native.full_iff.{u} (a : Ockhamist.Native.Fm) : Native.R a ↔ FullValid.{u} a.tr`.
The direct native-semantics acceptance theorem is `Ockhamist.Native.original_full_completeness` (see [VERIFY.md](VERIFY.md)); it uses only bare trees, actual maximal histories, point valuations, and native formulas.
It concerns individual original-language formulas, not strong completeness for arbitrary sets
of premises. No bundled-completeness parameter remains: `Ockhamist.Native.bundled_complete`
is also proved from the original axioms and the fresh theorem-level IRR rule.
All time modalities are strict; at a fixed moment atoms are instantaneous and the full history
quantifier ranges over all actual extensional maximal chains. Repeated LC parameters are permitted.
See `Ockhamist/Complete.lean` for both endpoints, `Ockhamist/Native.lean` for the exact
native grammar, axioms and rules, and `Ockhamist/Semantics.lean` for the model definition.
The conditional results and outstanding items in the **historical** checkpoint notes below
describe earlier versions only. Private, not published. No network or mathlib needed.

**Historical checkpoint 1.** Pure Lean 4
with Std, pinned to v4.33.0-rc1. No mathlib download, external prover, new
axiom, admitted lemma or Git remote is used.

## Reproduce
With the pinned toolchain on PATH: `lake build` then `lake env lean --trust=0 Audit.lean`.
The audit prints the actual axiom sets. Standard classical choice,
propositional extensionality and quotient soundness are allowed foundations.
The two different terms below matter: a **history** is a subset maximal among
chains of the underlying strict tree order; a **designated history** is a history
selected by a covering bundle. Full means all actual maximal chains are designated.
The historical modality in a legal bundle does not range over omitted histories.

## Implemented
- `Semantics.lean`: finite formulas; instantaneous atoms; strict same-history
  future/past; current possibility; true maximal chains, designated bundles and full
  models; proof that historical possibility is settled and the formula Eα
  expresses occurrence somewhere on one history (hence is constant along it).
- `Guard.lean`: FI291.1, finite original guard ◇F(χ ∧ α). From an initial
  kernel's type-access contract, same-component strict time order, lower-closed
  incidence and a formula-definable block of defective parameters, the guard
  holds at all D occurrences and at no strict successor. Neither α nor χ
  is required settled. The strict future occurrence is an actual witness.
- `Compact.lean`: direct nested-nonempty-compact-block proof of the Baire
  avoidance conclusion, not an invocation of a Baire or zero-existence axiom;
  uniform single-parameter modulus as in UW291.1.
- `Local.lean`: FI291.1–2 feed the same finite syntactic guard into the
  closed-defect proof; the guarded finite-LC branch of LC291.1 is explicit.

## Historical checkpoint 1: obligations at that time
Nothing in this checkpoint declares an unconditional full-completeness
theorem. Source construction from R-consistency (R103), exact F/P/C from
domain saturation, condensation and structural GS284/CC288, construction of
the compact parameter space and its bases, identification of the concrete
kernel/zero property and closed-defect cover, the finite LC argument for
a guarded node (RN285), and OU287's representation accounting for **all**
actual maximal histories must be connected/verified. Reynolds theorem-level
IRR is not an open-assumption rule. The paper is formula-wise, not strong
completeness. An argument parameterized by a guard, finite-LC, or a representation
does not close any of these obligations.

Primary source: the owner's frozen R289 corpus (GS284.9–11, CC288.1–4,
RN285.5, OU287.7, R103.7–12) and R291, 2026-12-10. No proof sources or
user credentials are included in this code-only checkpoint.


## Checkpoint 2 — real spectrum, not an abstract Baire axiom
- Saturation: all three strict-F/strict-P/current domains now have their
  exact simultaneous complete type images, including the converse F/P law.
  Tree legality yields actual common-past routes (first proving that each
  maximal chain contains all predecessors of each of its points).
- RealizedCompact: finite-conjunction tests prove compactness of composable
  modally presented domains and of the entire realized type spectrum. No
  model-theoretic compactness theorem is assumed for this implication.
- Cylinders: actual E-signature components meeting a type-definable locus
  have compact finite-coordinate cylinders; the projection of every
  type-definable set to component parameters is closed. A parameter records
  the same history, not a selected occurrence or history-independent atom.
- Enumeration: explicit Nat surjection onto original formulas.
- Concrete: `concrete_nonFI` now proves the dense zero-slice theorem WITHOUT
  prior topological/Baire/closed-defect/zero-identification hypotheses.
  It assumes source three-domain saturation, a condensation spectrum,
  a D-locus defined by a *family* of formulas, agreement of components
  with E-signatures, access to the initial kernel and non-FI. Its conclusion
  says all D-types of the chosen component reach all other D-types in the
  same strict future relation (including themselves). `reflexiveSlice_actual`
  obtains actual future witnesses. These are the specific remaining source
  interfaces, not an unconditional proof of full completeness.

## Checkpoint 3 — original LC and the past step of source separation
- FiniteLC: exact finite possibility-guarded cyclic LC formula (at least
  two positions; repetition legal), semantic response and finite traversal on
  **one** designated history; simultaneous arbitrary clopen-region requests via
  actual C-type saturation are derived from finite responses.
- Separation: in a three-domain-saturated source, Boolean/future formulas
  over tests ◇α separate entire original types (GS284.4–7). Proof explicitly
  switches actual histories at a common point; distinguishes witnesses before,
  at and after it; transports all earlier times; and checks the backward
  modality. A colour-respecting future back-and-forth relation therefore
  relates only equal complete types. This is needed for terminal absorption.
- The source-from-consistency proof and OU287 genuine full construction are
  still open Lean obligations. No claim of full-formalized completeness.

## Checkpoint 4 — *both* local zero branches
`every_cyclic_slice` now proves the complete **local** all-Z step for
explicit GS/CC source data. The guarded branch no longer takes a
finite-LC-implies-zero premise. It uses only original finite LC instances at
a single represented point, including duplication of the guard, and C/F
saturation. Guard plus a finite list of nonempty requests is a permitted
(overlap allowed) choice of LC parameters; recurrence on the one selected
history reaches each request. F-saturation realizes whole colour signatures;
a future-stable relation then identifies same-colour slice types, giving
genuine strict future access to every type in the chosen slice (even itself).
No terminal-SCC or closure-from-the-conclusion axiom. Non-FI uses the
independently checked closed-defect argument. Needs concrete condensation,
source-from-consistency and OU287 before formula-wise completeness is checked.

## Checkpoint 5 — actual saturated source, no structural premises for local Z
The main local kernel declaration is now
`Ockhamist.Canonical.original_finite_LC_gives_actual_zero`.
For **any** legal source M, take actual F/P/C type saturation, an actual
occurrence d at a cyclic colour, and the original finite LC instances at d.
Then there is an actual occurrence z on its condensation node such that
any two occurrences p,q on this node and in z's time component have a
strict future witness r on p's own actual history realizing q's entire type.
No condensation, complete-initial-kernel, compact-basis, closed-defect,
support-absorption, or zero-existence hypothesis remains in this declaration.
Condensation is constructed from the realized principal downsets of
the colour reachability preorder. Its node is type-definable by finite
forward/backward colour tests. A genuine predecessor on the target history
plus exact C/F/P type images discharges the requisite kernel-access property.
The strict kernel conclusion (in particular p=q is permitted) also yields
the manuscript's single reflexive SCC at the selected nonempty slice.

Two semantic regression theorems are checked. In the infinite comb,
a covering bundle of actual maximal exit paths validates □Fp at the root
but the same underlying tree made full does not: the infinite spine is an
actual omitted maximal chain. In the three-point fork, ◇χ and ◇Fp hold
separately while ◇F(χ∧p) fails for χ=¬E p.

**Remaining distinction:** this is the unconditional local R291 theorem
*inside the stated class of saturated LC-valid sources*. The global
R103 existence of such a source from theorem-level consistency and OU287's
genuine full (all maximal branches) representation are NOT thereby certified.

## Checkpoint 6 — calculus identity and two-sorted source
- Primary text: Mark Reynolds, *An Axiomatization of Prior's Ockhamist Logic
  of Historical Necessity*, Advances in Modal Logic **4**, pp. 355–370, 2003.
  §3 (printed pp. 358–359) gives L1–L4 and their indicated mirrors, BK/BT/BE,
  HN/MB, instantaneous ANF(p), theorem necessitation and theorem-level IRR
  with p absent from the conclusion. L2 in the display is future transitivity;
  the other displayed mirrored schemes are recorded separately. §5 (p. 362)
  gives original LC for *every* positive n. §6, p. 363 adds it to B.
  Original source: https://ceur-ws.org/Vol-86/17-Reynolds.ps
- The syntax uses ¬,∧,F,P,◇ with Boolean and universal modalities as finite
  definitions. Only tautological *patterns* have unrestricted formula
  substitutions. There is no rule for replacing atoms in arbitrary theorems.
  The unmodified IRR discharges no open premises.
- Historical checkpoint 5 needed LC only at arities n≥2. The production
  calculus now quantifies over ALL n>0 as in §5, including n=1. Giving it
  the full list does not add anything to our proof of zero: the construction
  actually uses cycles of size 2+length(requests), with repeated guard.
  The one-position consequent/antecedent each says the same transition twice
  in LC₂[f,f], equivalent by Boolean idempotence; no stronger infinitary rule.
- R103.7–8: global necessity has genuine truth at every occurrence of a
  connected bundle, and globally prefixing a closed theorem is derivable in
  the actual Hilbert system. R103.9/12: first-order standard translation is
  defined by recursion into native *two-sorted syntax* with de Bruijn variables;
  raw historical objects must be extensional actual maximal chains by the
  first-order comparable-maximality condition. The translation truth lemma
  and the actual F/P/C saturation consequences of one-variable FO saturation
  over the two named parameters are kernel checked. This does **not** yet
  construct the required FO compact model/ultrapower from R-consistency.

## Checkpoint 7 — R103 finite stages and actual ultraproduct foundations
- With Reynolds' *bundled* base completeness as an explicit upstream
  input, `finite_stage_sequence` chooses genuine legal stage models: each
  witnesses ¬φ, and every fixed R theorem is eventually globally true.
- No nonprincipal ultrafilter is postulated. Pure Std development proves a
  maximal principle from coherent well-ordered choice segments, then builds
  a maximal proper filter extending the cofinite filter, and proves it is
  an ultrafilter. The two-sorted quotient ultraproduct satisfies Łoś for every
  finite FO formula under arbitrary time/history assignments.
- A single representative sequence realizes all clauses of a countable
  finitely satisfiable type, using the greatest locally realizable prefix
  at each coordinate and the ultrafilter tails. This diagonal lemma is
  independent of the Ockhamist modal statements.
- **Not a finished R103 construction yet:** connect all first-order legality
  axioms, the actual original-language modal types and the selected global
  R constraints to the quotient structure. The B completeness prerequisite
  and OU287 all-actual-maximal-histories construction are unclosed.

## Checkpoint 8 — the R103 source, end to end relative to B
`Reynolds.saturated_source` now takes exactly the historical bundled-base
completeness statement and failure of R-derivability of a formula. It produces
one legal three-domain-saturated bundled countermodel in which **all** original
R theorems hold at **every** occurrence. No FO compactness, saturation,
ultrafilter, or source is supplied as a hypothesis. It does not claim the
countermodel is full. Legal two-sorted ultraproduct factors remain actual
maximal-chain bundles via first-order comparability, coverage and extensionality.
Every finite-arity FO language is explicitly countable; product saturation
uses a single coherent element for each type. The initial nonprincipal filter
and proof of Łoś are both constructed here.

Independent final gaps still include the original B-completeness theorem
and the unrestricted OU287 construction of a **full** target with truth
preserved on actual maximal histories. Do not use this archive as a claim
that the full theorem has been kernel checked.

## Checkpoint 9 — classifying every actual history of spliced trees
- `Attachment.onto_actual`: graft arbitrary nonempty trees after entire
  selected base maximal chains. Every maximal chain in the resulting tree
  either remains on an ungrafted old chain, or traverses an entire recipient
  history plus an actual maximal history in exactly one graft. The converse
  is `Attachment.label_max`; no designated-cover assumption.
- `Canonical.disjoint_jumps_countable`: disjoint strict jumps in the
  saturated source condensation inject into ℕ, using separation of a
  realized type from a principal downset by an original finite formula.
- `Address.all_actual` + `trace_max`: the full address-tree maximal-chain
  classification, for presented nonempty blocks and their legal exits. All
  well-ordered tagged exit addresses form a SET of predicates; restrictions,
  unique next event, successor and union of compatible addresses are built,
  not assumed. The union of a history's visited addresses must be its visited
  last address (otherwise one can add a point there); its terminal block
  chain cannot be an exit. Conversely each terminal actual non-exit chain
  defines a genuine maximal history. This handles limit addresses directly,
  not just the finite levels or a selected covering bundle.
- Still to construct from the saturated source: actual cyclic node limit
  receivers, local cutting/restart blocks and their type labelling/preservation
  through ALL reconstructed histories, plus the original B completeness.
  `all_actual` is a geometric theorem, not yet modal completeness.

## Checkpoint 10 — real receivers and relative temporal kernels
- `Canonical.directed_lub` and `cyclic_lub`: original-language compactness
  gives an actual realizing occurrence for the least upper node of a directed
  family. If every member has a strict successor in the family, the upper
  node is cyclic. The family can be uncountable. No abstract topology or
  externally given condensation order closure is required.
- `Construction.blockSystem` interprets the general address theorem in the
  actual source. Nonempty finite-successor addresses use their last exit's
  receiver; nonempty limit addresses use the actual cyclic least upper bound.
  Malformed raw predicates are never relied upon for valid limit addresses.
- `Canonical.omitted_receiver` produces a genuine cyclic receiver for each
  omitted nonempty ACTUAL maximal source history, including ones with no
  largest node. Every strictly earlier condensation node is actually visited.
- `Temporal.endpoint`, `initial_kernel`, `core_unique`: construct first and
  last time-SCCs on each nonempty slice, not a first/last physical moment.
  At a cyclic entry the initial kernel contains exactly one complete type per
  colour and has the two required exact strict source P/F images.
- Missing: construct relative cores, strict cuts and their complete labels;
  produce the open macroblocks and the semantic preservation and final
  source-tree graft. Original bundled B completeness also remains unproved.

## Checkpoint 11 — actual relative cuts, no loss of F/C, and prefix coherence
- `Cut.Anchors.lift_restrict`, `restrict_lift`: the nonempty trace on an
  upward cut over a linearly ordered set of anchor moments is an actual
  maximal chain; restore the unique entire deleted common prefix to recover
  the original history. Histories do not silently merge under restriction.
- Core and strict cuts are now actual source subtrees. `exact_label_image`
  gives untouched F/C witnesses and exactly the retained P witnesses for
  the *original labels*, not an incorrect claim of local truth invariance
  for P. `cyclic_trace_range` and `strict_trace_range` identify the retained
  node ranges ≥E and >E. `core_all_types` realizes the whole source spectrum
  at/above E in the core, not just its colours; `cut_receiver` treats omitted
  actual histories relative to either kind of cut.
- `zero_at_cut_param` takes one original zero witness, a shared strictly
  higher actual moment, and a parameter reaching that node or higher. It
  derives the ENTIRE E-slice zero-property for the parameter; neither the
  original zero witness's component nor its history is substituted for it.
- `pre_node_agrees`: histories which share a point and a time component
  agree in complete original type at every common point of a STRICTLY
  earlier condensation node. Their types at the shared later point may
  differ. This pays the critical independence step for choosing prefix labels.
- These are verified primitives for the open-macroblock labels/restart
  construction. The unrestricted completeness theorem is still not complete.

## Checkpoint 12 — realized macroblocks, exact exits, coverage of address intervals
Labels below the receiver are fixed in complete type via a shared strictly
higher guard. Boundary labels have exact strict past, forward soundness and
all pre-receiver future witnesses; no extra future at the boundary is claimed.
The actual restart tree uses only finite words (no artificial terminal point
at infinity). ALL maximal histories either make finitely many restarts and
stop at a non-pure actual history or are exactly an infinite stream of pure
segments. Each stream is proved maximal and distinct from the finite class.
From a saturated source valid for the original finite LC instances one
constructs actual relative trees for every cyclic entry, using its own
zero-segment witness. At exits the next address rank is the *unique least
upper bound* of the actual final omitted cut-history. Every actual maximal
history in the resulting relative tree is accounted for by a terminal trace;
arbitrarily long compatible addresses are included. No intermediate source
node between the root and terminal rank is skipped by the exit intervals.
Outstanding: attach semantic labels coherently across restart pieces and
across address boundaries on the same actual history, then glue the original
tree and prove formula preservation. The published bundled-base completeness
is still a separate upstream input, not a theorem of this package.

## Checkpoint 13 — all five local label cases (compressed manuscript Lemma 5.6)
Read against all 22 pages of the owner's new shortened proof. Section 4.3
uses the permitted overlapping list [D,U1,...,Ur]; the earlier checked
`regionCycle` used an additional copy of the guard, already permitting
overlap and repetitions. Thus no exclusivity or stronger LC is assumed.
The original n>0 calculus includes LC1, while the singleton use can also be
made with the repeated LC2. Section 6.2 takes a successor cardinal bound
only for set-sizedness. The constructive address code here instead stores
wellordered predicates on a set of strictly ranked exit events; no missing
ordinal-length bound or countability axiom is imposed.

A `Track` on one actual history has an original physical moment and a
single time index for every label. Forward soundness, back-lifting every
eligible strict past/future type, and range are kernel checked on that line.
`goodTrack` retains an actual designated leaf, whereas `omittedTrack`
uses precisely its least upper receiver and any chosen incident initial
type. On an open exit it pays all ranks strictly below the receiver;
if the receiver is physically reached its labels must lie in its initial
kernel. Finite pure segments pay the strict past before each point; they
are NOT claimed fair by themselves. `streamPulse` proves strict future
fairness on an infinite pure restart by reaching a genuine point of the
*next whole segment*. `strictGraft` proves the missing E-types are
exactly initial for this terminal parameter, using an actual strict-cut
anchor shared with the original zero witness. Both kinds of physical
ordered sums use onto maps of the SAME full actual history.
`accepted_local` and `exit_local` cover all five §5.6 patterns with
the respective ranges/exact strict F,P witnesses. They do not yet
establish current-history type surjectivity at each macro-point, nor
the global spine gluing; the complete formula theorem is not certified.


## Checkpoint 14 — arbitrary addresses, all current witnesses, arbitrary tracks
`suffix_unique` proves that any two fully future-exact labels agree in
COMPLETE original type on an embedded future-closed suffix sharing physical
origins, even with different choices of past labels or indices. It uses
the already verified future-settled fragment separation, NOT uniqueness of
representative occurrences. This makes `Entry.current_onto` robust under
any choices of accepted tracks: every original type at the very same
physical moment is realized on an accepting actual history. The witness
is an actual good source leaf placed at the very same finite word, or an
actual strict-cut leaf. `address_current_onto` realizes the same universal
choice-independent conclusion at EVERY point of the address tree.
`all_relative_tracks` now proves exact strict temporal type images and
coverage for EVERY actual maximal relative history, with no limit on the
ordinal complexity of the address. The terminal fixes a component just
once; all earlier exits and their initial kernels are constructed at that
index. Same-node cross-boundary pairs use the initial kernel instead of
mistaking equality of ranks for strict temporal order. Gapless windows
cover all Borel/ordinal cases without assuming an actually attained
supremum. Outstanding: attach these relative full trees above each omitted
history of the original source and prove the final truth and countermodel
theorem. The published bundled source calculus theorem remains separate.


## Checkpoint 15 — full representation, final root gluing and all-formula truth
The source's carrier is INCLUDED as the actual old moments, with one
relative tree attached above each and only each omitted maximal history.
`all_full_tracks` constructs a full strict past and future track on
EVERY actual maximal resulting history. `full_current_onto` realizes
each source current type on an actual full history at the identical physical
point. `fullModel.allowed` is identically True on the subtype of ALL
maximal chains, not a selected family, and its valuation factors through
the old physical moment. The structural induction `truth` preserves
all original atoms, Boolean cases, strict F/P and historical possibility.
`old_faithful` preserves EVERY old occurrence at its own old point.
`full_representation` has as inputs just an actual three-domain-
saturated source, validity of each original finite LC schema at each
designated source occurrence, and an occurrence. No local/global geometry,
future fairness, ordinal traversal, full representation or axiom is supplied.
`Reynolds.full_complete_from_bundled` derives
  BundledCompleteness → ∀a, FullValid a → R a.
The only external mathematical antecedent of that syntax-to-semantics
implication is now precisely the published bundled **B** completeness:
∀ f, ¬B(¬f) → ∃ a legal bundled model with an occurrence satisfying f.
This is a function argument, not a newly declared Lean axiom. The
base completeness theorem itself and the other direction (original R's
soundness on all full trees) have NOT yet been kernel-certified here.


## Checkpoint 16 — full soundness and native-calculus audit
The transfinite-tail issue for finite LC has been eliminated in Lean:
`fair_history` uses a maximal cofinally-fair partial chain and extends
it to an ACTUAL maximal history. Any unpaid demand past its whole fair
part would generate a new strictly ascending cycle chain and contradict
maximality. Merely taking one omega-chain would not justify the claim
when that chain has an upper bound. All finite LC including length one
are valid. `original_full_sound` checks every listed axiom, MP, theorem-
level generalization and the precise fresh-atom IRR rule by marking only
one physical moment (on every actual history through it).

Syntax-audit caution: Reynolds 2003 §2 uses G,H,box as *primitive*;
the current `Form` is a faithful **semantic** presentation with F,P,diamond
primitive. Proof of semantic equivalence of abbreviations does not by
itself yield a syntactic representation theorem for the Hilbert calculus
without generic substitution. The abstract completeness input and
`full_iff_from_bundled` at this checkpoint are phrased for the currently
encoded presentation. The representation theorem itself is unchanged.
The next module supplies the literal printed syntax/schemata and connects
them DIRECTLY to saturation/representation, rather than silently
postulating interderivability of two independently presented calculi.


## Checkpoint 17 — direct printed-syntax result, no assumed dualization of proofs
The external target is now `Native.Fm`: atoms, negation, conjunction,
and the THREE UNIVERSAL modalities. There is no bottom/diamond constructor.
False is a literal propositional contradiction; F/P/historical possibility
are the printed negated-box abbreviations. All printed schemes, finite
cycles with repetitions and n>0, MP, necessitation, and the fresh-atom
theorem-level IRR rule are encoded directly in `Native.Derives`.
`native_cycle_bridge` proves the actual local semantical equivalence
of arbitrary complete LC schemata across the two syntaxes, including all
nested modal positions and all finite lists. `quoted_cycle` covers
EVERY auxiliary cycle, not just those mentioned by the input formula.
`Native.source` reproves the original finite-syntactic consistency
to saturated source implication over boxed derivations. It never invokes
the putative completeness of a different Hilbert calculus or assumes
that interderivability can be substituted inside arbitrary theorems.
`Native.sound` is unconditional and native IRR's exact freshness
was checked. `Native.full_iff_of_bundled` now establishes
  Native.BundledComplete → ∀a:Native.Fm, Native.R a ↔ FullValid a.tr,
where tr interprets each printed box as universal over the indicated
semantic domain. Thus the earlier notation concern is closed directly.
Sole remaining upstream mathematical assumption: `Native.BundledComplete`
(Reynolds 2003, printed p.359 §4, Lemma 1, with chronicle sketch on p.361).


## Checkpoint 18: internalizing the published bundled theorem

This starts discharging the sole CP17 antecedent, bundled completeness of native Hilbert B. A theorem is not a primitive propositional entailment: `byBool` produces the printed TAUT instance with a checked skeleton replacement. Local fresh IRR can name the last point of an arbitrary guarded finite F/P/C zigzag: reverse the actual modal path, impose a single fresh marker, and reverse back. Countable Lindenbaum enumeration now yields actual complete named Boolean theories for every B-consistent formula. Running it within the same canonical point’s diamond-permission predicate gets modal witnesses for all three operators amongst *named* points, plus the converse F/P square and irreflexivity. No stronger or nested IRR axiom is introduced. This is not yet a bundled tree or an unconditional final completeness theorem. Next: canonical geometry and coherent bundled tree unravelling.


## Checkpoint 19: unconditional whole-calculus theorem

The published native B antecedent is now itself a theorem. Named canonical strict time columns satisfy both L4 directions and HN past lifting at corresponding instants. A finite itinerary of genuine, live switches unfolds these columns into true branches, without requiring a countable bound on their order types. Temporal lines embed with their exact order, including their whole past. The earliest omitted switch proves maximality even at limit cuts. Every named alternative at the same physical moment extends there along an actual designated history, or is proved identical at a terminal point by MB, HN and modal induction. The model truth lemma covers all three boxes and only instantaneous atoms. For each universe, the unconditional theorem `Native.full_iff` has just the original formula as argument. It combines unconditional bundled B completeness, the original literal-calculus LC saturation, full representation, and unconditional full soundness. The full-model construction quantifies over *all extensional maximal chains*; finite-code branches are only the intermediary bundled witness, never the definition of full. No publication, upload to version control, or user-computer transfer.


## Checkpoint 20: external native-semantics acceptance gate

`Native.original_full_completeness` is the same unconditional theorem in a directly inspectable notation independent of the internal semantics translator. An actual history is an arbitrary extensional maximal chain; `Actual` uses literal G/H/□ recursion in the native AST and no allowed-history filter. `VERIFY.md` gives the printed source correspondence, exact statement, tests and reproducible commands. From a clean archive with the pinned offline toolchain run `sh verify.sh`. The checker is a fresh replay by the Lean kernel, not a second implementation of a verifier.

