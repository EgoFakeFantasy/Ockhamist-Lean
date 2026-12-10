import Ockhamist.StrongCompactness

/-! # Strong completeness for local premises in Reynolds's original language

A local derivation is an original R theorem, without open assumptions, of
the implication from a finite conjunction of premises. In particular the
original rules of necessitation and IRR are not applied to open assumptions.
The end statement uses only bare trees, point valuations, and one actual
maximal history passing through the evaluation point. -/
namespace Ockhamist.Native
universe u

def LocalEntails.{w} (Γ : Fm → Prop) (a : Fm) : Prop :=
  ∀ (T : Tree.{w}) (V : Nat → T.Moment → Prop) (h : T.Hist) (x : T.Moment),
    h.val x → (∀ b,Γ b → Actual T V b h x) → Actual T V a h x

def FromPremises (Γ : Fm → Prop) (a : Fm) : Prop :=
  ∃ L : List Fm,(∀ b,b∈L → Γ b) ∧ R ((Fm.allOf L).imp a)

theorem actual_allOf (T : Tree) (V : Nat → T.Moment → Prop) (h : T.Hist) (x : T.Moment) (L : List Fm) :
    Actual T V (Fm.allOf L) h x ↔ ∀a,a∈L → Actual T V a h x := by
  induction L with
  | nil =>
    constructor
    · intro _ a m; cases m
    · intro _ both; exact both.2 both.1
  | cons a ls ih =>
    change (Actual T V a h x ∧ Actual T V (Fm.allOf ls) h x) ↔ _
    rw [ih,List.forall_mem_cons]

theorem actual_imp (T : Tree) (V : Nat→T.Moment→Prop) (h : T.Hist) (x) (a b : Fm) :
    Actual T V (a.imp b) h x ↔ (Actual T V a h x → Actual T V b h x) := by
  change (¬(_ ∧ ¬_)) ↔ _
  exact ⟨fun f g=>Classical.byContradiction (fun n=>f ⟨g,n⟩),fun f ⟨g,n⟩=>n (f g)⟩

theorem local_sound (Γ : Fm→Prop) (a) : FromPremises Γ a → LocalEntails.{u} Γ a := by
  rintro ⟨L,sub,proof⟩ T V h x hx g
  exact (actual_imp ..).1 ((original_full_completeness ((Fm.allOf L).imp a)).1 proof T V h x hx)
    ((actual_allOf T V h x L).2 (fun b mem=>g b (sub b mem)))

private theorem finite_refuter (L : List Fm) (a : Fm) (no : ¬R ((Fm.allOf L).imp a)) :
    ∃ (T : Tree.{u}) (V : Nat→T.Moment→Prop) (h : T.Hist) (x : T.Moment),
      h.val x ∧ (∀b,b∈L → Actual T V b h x) ∧ ¬Actual T V a h x := by
  apply Classical.byContradiction; intro none
  apply no; apply (original_full_completeness.{u} _).2
  intro T V h x hx
  apply (actual_imp ..).2; intro g
  exact Classical.byContradiction (fun bad=>none ⟨T,V,h,x,hx,(actual_allOf ..).1 g,bad⟩)

theorem original_strong_completeness (Γ : Fm→Prop) (a : Fm) :
    FromPremises Γ a ↔ LocalEntails.{u} Γ a := by
  refine ⟨local_sound Γ a,?_⟩
  intro entails; apply Classical.byContradiction; intro notProof
  let S (b : Fm) := b=a.neg ∨ Γ b
  have finite (L : List Fm) (sub : ∀ b,b∈L → S b) :
      ActualSatisfiable.{u} (fun b=>b∈L) := by
    classical
    let K := L.filter (fun b=>decide (Γ b))
    have used : ∀b,b∈K → Γ b := fun _ mem=>of_decide_eq_true (List.mem_filter.mp mem).2
    have no : ¬R ((Fm.allOf K).imp a) := fun pr=>notProof ⟨K,used,pr⟩
    obtain ⟨T,V,h,x,hx,old,bad⟩ := finite_refuter.{u} K a no
    refine ⟨T,V,h,x,hx,?_⟩; intro b mem
    rcases sub b mem with rfl | yes
    · exact bad
    · exact old b (List.mem_filter.mpr ⟨mem,decide_eq_true yes⟩)
  obtain ⟨T,V,h,x,hx,all⟩ := (actual_compactness.{u} S).2 finite
  exact (all a.neg (.inl rfl)) (entails T V h x hx (fun b gb=>all b (.inr gb)))

/-- Semantic consequence, as well as satisfiability, has finite character. -/
theorem local_consequence_compactness (Γ : Fm → Prop) (a : Fm) :
    LocalEntails.{u} Γ a ↔ ∃ L : List Fm,(∀b,b∈L → Γ b) ∧ LocalEntails.{u} (fun b=>b∈L) a := by
  constructor
  · intro e
    obtain ⟨L,sub,proof⟩ := (original_strong_completeness Γ a).2 e
    exact ⟨L,sub,local_sound _ a ⟨L,fun _ mem=>mem,proof⟩⟩
  · rintro ⟨L,sub,ent⟩ T V h x hx all; exact ent T V h x hx (fun b m=>all b (sub b m))

end Ockhamist.Native
