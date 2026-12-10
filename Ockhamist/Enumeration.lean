import Ockhamist.Semantics

/-! Explicit surjection from ℕ onto the finite original countable language.
  There is no countability assumption hidden inside the Baire step. -/
namespace Ockhamist

def levels : Nat → List Form
  | 0 => [.bot,.atom 0]
  | n+1 => let l := levels n
           l ++ [.atom (n+1)] ++ l.map .neg ++ l.map .future ++ l.map .past ++ l.map .dia ++
           l.flatMap (fun a => l.map (Form.conj a))

theorem levels_step {a} {n} (h : a ∈ levels n) : a ∈ levels (n+1) := by
  simp [levels,h]

theorem levels_mono {a n m} (hn : a ∈ levels n) (h : n ≤ m) : a ∈ levels m := by
  induction m with
  | zero => have e : n = 0 := Nat.eq_zero_of_le_zero h; exact e ▸ hn
  | succ m ih =>
    rcases Nat.le_or_eq_of_le_succ h with le | rfl
    · exact levels_step (ih le)
    · exact hn

theorem levels_complete (a : Form) : ∃ n, a ∈ levels n := by
  induction a with
  | atom i => cases i with
    | zero => exact ⟨0,by simp [levels]⟩
    | succ n => exact ⟨n+1,by simp [levels]⟩
  | bot => exact ⟨0,by simp [levels]⟩
  | neg a ih | future a ih | past a ih | dia a ih =>
    obtain ⟨n,ha⟩ := ih
    exact ⟨n+1,by simp [levels,ha]⟩
  | conj a b ia ib =>
    obtain ⟨n,ha⟩ := ia
    obtain ⟨m,hb⟩ := ib
    have ha' := levels_mono ha (Nat.le_max_left n m)
    have hb' := levels_mono hb (Nat.le_max_right n m)
    refine ⟨max n m + 1,?_⟩
    have h : Form.conj a b ∈ (levels (max n m)).flatMap
        (fun x => (levels (max n m)).map (Form.conj x)) :=
      List.mem_flatMap.mpr ⟨a, ha', List.mem_map.mpr ⟨b,hb',rfl⟩⟩
    exact List.mem_append_right _ h

def nextPair : Nat × Nat → Nat × Nat
  | (a,0) => (0,a+1)
  | (a,b+1) => (a+1,b)

def diagonal : Nat → Nat × Nat := Nat.rec (0,0) (fun _ ab => nextPair ab)

private theorem sweep (a b : Nat) (start : ∃ n, diagonal n = (0,a+b)) :
    ∃ n, diagonal n = (a,b) := by
  induction a generalizing b with
  | zero => simpa using start
  | succ a ih =>
    have eq : a+(b+1) = a+1+b := by omega
    obtain ⟨k,hk⟩ := ih (b+1) (eq ▸ start)
    exact ⟨k+1,by change nextPair (diagonal k) = _; rw [hk]; rfl⟩

theorem diagonal_surjective (a b : Nat) : ∃ n, diagonal n = (a,b) := by
  have head : ∀ s, ∃ n, diagonal n = (0,s) := by
    intro s; induction s with
    | zero => exact ⟨0,rfl⟩
    | succ s ih =>
      obtain ⟨k,hk⟩ := sweep s 0 (by simpa using ih)
      exact ⟨k+1,by change nextPair (diagonal k) = _; rw [hk]; rfl⟩
  exact sweep a b (head _)

def formulaAt (n : Nat) : Form := (levels (diagonal n).1)[(diagonal n).2]?.getD .bot

theorem formulaAt_surjective (a : Form) : ∃ k, formulaAt k = a := by
  obtain ⟨n,ha⟩ := levels_complete a
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨k,hk⟩ := diagonal_surjective n i
  exact ⟨k,by simp [formulaAt,hk,hi,eq]⟩

end Ockhamist

