import Ockhamist.StrongCompleteness
import Ockhamist.Regression

/-! # Consequences and local-rule regression tests -/
namespace Ockhamist.Native
universe u

theorem actual_bot (T : Tree) (V : Nat → T.Moment → Prop) (h : T.Hist) (x) :
    ¬ Actual T V Fm.bot h x := fun both=>both.2 both.1

/-- A theory consistent in the finitary, original calculus is realized in a
single actual moment–history pair. Equivalently, strong completeness also
holds in the consistent-theory formulation. -/
theorem consistent_iff_actually_satisfiable (Γ : Fm → Prop) :
    (¬FromPremises Γ Fm.bot) ↔ ActualSatisfiable.{u} Γ := by
  constructor
  · intro no; apply Classical.byContradiction; intro none
    apply no; apply (original_strong_completeness.{u} ..).2
    intro T V h x hx all; exact (none ⟨T,V,h,x,hx,all⟩).elim
  · rintro ⟨T,V,h,x,hx,all⟩ d
    exact actual_bot T V h x (local_sound Γ Fm.bot d T V h x hx all)

theorem empty_premises (a : Fm) :
    FromPremises (fun _=>False) a ↔ R a := by
  rw [original_strong_completeness.{0},original_full_completeness.{0}]
  constructor
  · intro loc T V h x hx; exact loc T V h x hx (fun _ v=>v.elim)
  · intro th T V h x hx _; exact th T V h x hx

namespace LocalTests
open Regression.Fork

private def atRoot (_ : Nat) (y : tree.Moment) := y=Point.root
private theorem rootOn : l.val Point.root := x.through
private theorem leftOn : l.val Point.left := target.through

/-- An open assumption at a moment cannot simply be necessitated even in
the future direction. Both evaluations lie on the same maximal chain. -/
theorem open_future_necessitation_fails :
    ¬LocalEntails.{0} (fun q=>q=Fm.atom 0) (.box .f (.atom 0)) := by
  intro assumed
  have g:=assumed tree atRoot l Point.root rootOn (fun q eq=>eq ▸ (show atRoot 0 Point.root from rfl))
  have impossible : Point.left=Point.root := g Point.left leftOn trivial
  cases impossible

private def mark (n : Nat) := (Fm.atom n).and (Fm.box .p (.neg (.atom n)))

/-- The marker 1 is fresh for conclusion 0, but occurs in a local
assumption. Treating IRR as an open-assumption elimination is invalid. -/
theorem open_irr_fails :
    (¬(Fm.atom 0).mentions 1) ∧
      ¬LocalEntails.{0} (fun q=>q=(mark 1).imp (.atom 0)) (.atom 0) := by
  refine ⟨by change 0 ≠ 1; decide,?_⟩; intro assumed
  let V : Nat → tree.Moment → Prop := fun _ _=>False
  have h : Actual tree V ((mark 1).imp (.atom 0)) l Point.root := fun both=>both.1.1
  exact assumed tree V l Point.root rootOn (fun _ eq=>eq ▸ h)

/-- At the same root each premise is individually witnessed, but not on a
common history. Distinguishes full local consequence from premises tested at
a common moment with a separate history chosen for each one. -/
theorem different_histories_do_not_combine :
    let a := Fm.poss .f (.atom 0)
    Actual tree full.val a l Point.root ∧ Actual tree full.val a.neg r Point.root ∧
      ¬∃h : tree.Hist, h.val Point.root ∧ Actual tree full.val a h Point.root ∧
        Actual tree full.val a.neg h Point.root := by
  dsimp only
  constructor
  · exact fun all=>(all Point.left leftOn trivial) rfl
  · constructor
    · intro yes; apply yes; intro y onRight _ truth
      exact (show rP y from onRight) truth
    · rintro ⟨h,_,pos,neg⟩; exact neg pos

end LocalTests
end Ockhamist.Native
