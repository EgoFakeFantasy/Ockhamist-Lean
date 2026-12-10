import Ockhamist.Guard

/-! A constructive-basis compact intersection argument, separating the two
    elementary topological contracts from the statement about zero parameters.
    No Baire theorem is assumed. -/
namespace Ockhamist
universe u v

structure CompactBlocks (K : Type u) where
  Block : Type v
  mem : Block → K → Prop
  nonempty : ∀ b, ∃ i, mem b i
  covers : ∀ i, ∃ b, mem b i
  inter_at : ∀ b c i, mem b i → mem c i →
    ∃ w, mem w i ∧ (∀ j, mem w j → mem b j) ∧ ∀ j, mem w j → mem c j
  compact_nested : ∀ W : Nat → Block,
    (∀ n i, mem (W (n+1)) i → mem (W n) i) → ∃ i, ∀ n, mem (W n) i

def CompactBlocks.Closed {K : Type u} (B : CompactBlocks K) (A : K → Prop) :=
  ∀ i, ¬ A i → ∃ b, B.mem b i ∧ ∀ j, B.mem b j → ¬ A j

theorem dense_zero_of_no_interior {K : Type u} (B : CompactBlocks K)
    (bad : Nat → K → Prop) (zero : K → Prop)
    (closed : ∀ n, B.Closed (bad n))
    (noInterior : ∀ n b, ¬ ∀ i, B.mem b i → bad n i)
    (zerocrit : ∀ i, zero i ↔ ∀ n, ¬ bad n i) :
    ∀ b, ∃ i, B.mem b i ∧ zero i := by
  classical
  intro b
  have step (n : Nat) (w : B.Block) :
      ∃ c, (∀ j, B.mem c j → B.mem w j) ∧ ∀ j, B.mem c j → ¬ bad n j := by
    have hex : ∃ i, B.mem w i ∧ ¬ bad n i := by
      apply Classical.byContradiction
      intro none
      exact noInterior n w (fun i hi => Classical.byContradiction (fun h => none ⟨i,hi,h⟩))
    obtain ⟨i, hi, hn⟩ := hex
    obtain ⟨t, it, safe⟩ := closed n i hn
    obtain ⟨c, _, hc, ht⟩ := B.inter_at w t i hi it
    exact ⟨c, hc, fun j hj => safe j (ht j hj)⟩
  let W : Nat → B.Block := Nat.rec b (fun n w => (step n w).choose)
  have mono (n : Nat) : ∀ i, B.mem (W (n+1)) i → B.mem (W n) i :=
    (step n (W n)).choose_spec.1
  obtain ⟨i, hi⟩ := B.compact_nested W mono
  exact ⟨i, hi 0, (zerocrit i).2 (fun n => (step n (W n)).choose_spec.2 i (hi (n+1)))⟩

/-- UW291.1: choose the same parameter *before* constructing the modulus.
    This gives one monotone function for all finite tests, not a diagonal
    re-selection of the zero parameter. -/
theorem uniform_tests {I : Type u} (Z : I → Prop) (T : I → Nat → Nat → Prop)
    (hz : ∃ i, Z i) (eventual : ∀ i, Z i → ∀ n, ∃ m, T i n m)
    (weakens : ∀ i n m l, m ≤ l → T i n m → T i n l) :
    ∃ (i : I) (g : Nat → Nat), Z i ∧ (∀ n, n ≤ g n) ∧ (∀ n, g n ≤ g (n+1)) ∧
      ∀ N n, n ≤ N → T i n (g n) := by
  classical
  obtain ⟨i, zi⟩ := hz
  let f (n : Nat) := (eventual i zi n).choose
  let g : Nat → Nat := Nat.rec (f 0) (fun n r => max (n+1) (max r (f (n+1))))
  have nle : ∀ n, n ≤ g n := by
    intro n; cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact Nat.le_max_left _ _
  have mle : ∀ n, f n ≤ g n := by
    intro n; cases n with
    | zero => exact Nat.le_refl _
    | succ n => exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  refine ⟨i, g, zi, nle, fun n => Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
    fun _ n _ => weakens i n (f n) (g n) (mle n) (eventual i zi n).choose_spec⟩

end Ockhamist

