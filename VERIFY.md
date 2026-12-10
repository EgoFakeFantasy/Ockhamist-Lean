# Acceptance record and reproduction

Run `sh verify.sh` at the root of a freshly unpacked copy. The toolchain is Lean 4.33.0-rc1, pinned by `lean-toolchain`; Std is bundled; there are no dependencies to fetch. Python 3 is used for the acceptance checks, not for mathematical inference. `leanchecker --fresh` replays compiled declarations and their transitive imports in another, initially empty Lean kernel environment; this is **not** a second, independently implemented kernel.

## What theorem is certified?

`Ockhamist.Native.original_full_completeness.{u}` in `Ockhamist/Acceptance.lean`:

```lean
(a : Native.Fm) →
  (Native.R a ↔ ∀ (T : Tree.{u}) (V : Nat → T.Moment → Prop)
    (h : T.Hist) (x : T.Moment), h.val x → Native.Actual T V a h x)
```

Only the formula is an input. No typeclass argument, countability requirement on models, saturation, prescribed bundle, reflection principle, compactness hypothesis, or external completeness lemma. This is theorem/validity equivalence, not arbitrary-premise strong completeness, decidability, or any additional priority claim. The native denotation independently fixes G = all strictly later points on the same history, H = all strictly earlier points on that same history, □ = every actual maximal history through the same point, and atoms = V(n,x). The tree is a strict partial order with linear pasts and common weak predecessors. The quantified histories are extensional subsets maximal by inclusion amongst all chains.

## Source alignment

Mark Reynolds, *An Axiomatization of Prior’s Ockhamist Logic of Historical Necessity*, Advances in Modal Logic 4 (2003), pp. 355–370:
- Printed p. 357 §2: countably many point-atoms, ¬, ∧, G, H, □. Auxiliary ∨, →, F, P, ◇, G≤, and ⊥ are definable, not additional primitives.
- Pp. 358–359 §3: propositional tautological instances, temporal K and its mirror, forward L2, L3/L4 with their mirrors, BK/BT/BE, HN, MB, ANF for atoms only. MP, three necessitations and theorem-level IRR with the named atom absent from the conclusion. No unrestricted substitution rule. See `Native.Base`, `Native.Derives`; original printed H = project name `Native.R`.
- Pp. 359–361 §4 Lemma 1: bundled completeness independently proved as `Native.bundled_complete`; not used as an unproved axiom. A covering bundle may omit actual maximal histories in this intermediate theorem.
- P. 362 §5: the LC cycle ranges over every n>0. Each parameter is an arbitrary formula, repetitions allowed, n=1 allowed. Labels are historical possibilities of parameters; the antecedent permits a history switch before F and the consequent keeps that F on the chosen history. Both sides include the current point via G≤. `Native.NativeCycle.schema` is literal within this syntax.
- §6 Theorem 4: adding these LC instances to B gives the stated system. Formula-wise soundness and completeness both appear in the biconditional.

## Proof and falsification checks

1. `Construction.full_representation` and `Construction.old_faithful` realize every original source occurrence preserving every formula; `really_full` designates every actual maximal chain.
2. `Native.bundled_complete` uses the original IRR to name guarded finite paths. `World.past_lift`, `Unfold.path_maximal`, and `Unfold.Coord.alternative` check matching strict predecessors, actual maximality (including terminal and limit possibilities), and witnesses at exactly the same moment.
3. `Native.source` plus the now-proved bundled result yields the legal saturated source for each non-theorem, with all required finite LC instances. `Native.full_iff` has no residual upstream premise.
4. `Regression.Comb.distinguishing_formula`: on the same infinite tree and point valuation, all finite exit histories make □Fp true at the root; full inclusion of the infinite spine makes it false.
5. `Regression.Fork.separate_yes_combined_no`: two separate possible witnesses do not imply one guarded future witness on a single history.
6. `verify.sh` checks the source negatives, compares every requested declaration against the Lean-foundation allowlist, and replays the whole library with its imports. Standard foundational axioms are propext, Classical.choice and Quot.sound; no new axiom/assumed theorem/admitted proof is present.


## Arbitrary local premises: stronger acceptance gate

Run `sh verify-strong.sh` in the root. It clears the Lake build cache, runs the source scan, builds, checks the transitive axiom allowlist and replays the complete import closure in an empty kernel. It then re-elaborates each of the three new modules at trust zero and replays every project module individually, comparing the observed list against the source manifest. In addition to the unchanged formula-wise endpoint, the audited declarations include the source realizing all premises at one incident pair, semantic compactness, strong completeness, consequence compactness, the consistency/satisfiability equivalence, and counterexamples to applying necessitation or IRR to open premises. See [the proof note](docs/strong-completeness.zh.md).
