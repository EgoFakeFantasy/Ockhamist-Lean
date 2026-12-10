import Ockhamist.Ultra

namespace Ockhamist.Foundation
universe u

private noncomputable def greatest (P : Nat → Prop) : Nat → Nat := by
  classical
  exact Nat.rec 0 (fun n last => if P (n+1) then n+1 else last)

private theorem max_bounded (P : Nat → Prop) (n) : greatest P n ≤ n := by
  classical
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    by_cases h : P (n+1)
    · simp [greatest,h]
    · simpa only [greatest,if_neg h] using Nat.le_trans ih (Nat.le_succ n)

private theorem max_good {P : Nat → Prop} (p0 : P 0) (n) : P (greatest P n) := by
  classical
  induction n with
  | zero => exact p0
  | succ n ih => by_cases h : P (n+1) <;> simp [greatest,h] at * <;> assumption

private theorem max_dom {P : Nat → Prop} (n k) (kn : k ≤ n) (pk : P k) : k ≤ greatest P n := by
  classical
  induction n with
  | zero => exact kn
  | succ n ih =>
    by_cases h : P (n+1)
    · simpa [greatest,h] using kn
    · have le : k ≤ n := (Nat.le_or_eq_of_le_succ kn).resolve_right (fun e => h ((Iff.of_eq (congrArg P e)).1 pk))
      simpa only [greatest, if_neg h] using ih le

private theorem finite_ae (U : FreeUltra) {P : Nat → Nat → Prop}
    (k : Nat) (h : ∀ j, j < k → U.large (P j)) : U.large (fun n => ∀ j, j < k → P j n) := by
  induction k with
  | zero => exact U.up U.top (fun _ _ _ j => by omega)
  | succ k ih =>
    apply U.up (U.inter (ih (fun j hj => h j (by omega))) (h k (by omega)))
    intro n pair j less
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ less) with lt | rfl
    · exact pair.1 j lt
    · exact pair.2

/-- A nonprincipal-ω ultraproduct realizes any countable one-variable type
with finite prefixes satisfiable modulo U. Parameters may vary with the index.
We construct one coherent sequence of witnesses via the largest locally
realizable prefix of length ≤n; never pick a new sequence for each clause. -/
theorem countable_diagonal (U : FreeUltra) {X : Nat → Type u} (base : ∀ n, X n)
    (R : ∀ (_j n : Nat), X n → Prop)
    (fin : ∀ k, ∃ f : ∀ n, X n, ∀ j, j < k → U.large (fun n => R j n (f n))) :
    ∃ f : ∀ n, X n, ∀ j, U.large (fun n => R j n (f n)) := by
  classical
  let ok (n k : Nat) := ∃ y, ∀ j, j < k → R j n y
  have ok0 (n) : ok n 0 := ⟨base n,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have good (k) : U.large (fun n => ok n k) := by
    obtain ⟨f,hf⟩ := fin k
    exact U.up (finite_ae U k hf) (fun n all => ⟨f n,all⟩)
  let depth (n : Nat) := greatest (ok n) n
  have paid (n) : ok n (depth n) := max_good (ok0 n) n
  let g := fun n => (paid n).choose
  refine ⟨g,fun j => ?_⟩
  apply U.up (U.inter (U.tail (j+1)) (good (j+1)))
  intro n ⟨bound,h⟩
  have move : j+1 ≤ depth n := max_dom n (j+1) bound h
  exact (paid n).choose_spec j (by omega)

end Ockhamist.Foundation

