import Ockhamist.FOSaturation

namespace Ockhamist.Reynolds

theorem base_in_R {a} (p : B a) : R a := by
  induction p with
  | basic ax => exact .basic ax
  | lc hap _ => cases hap
  | mp _ _ i j => exact .mp i j
  | gen d _ ih => exact .gen d ih
  | irr n fresh _ ih => exact .irr n fresh ih

theorem allOf_derivable {L} (xs : List Form) (h : ∀ a ∈ xs, Derives L a) :
    Derives L (.allOf xs) := by
  induction xs with
  | nil => exact .basic (.taut (.neg .bot) (fun _ => .bot) (fun _ e => e))
  | cons a xs ih =>
    exact andIntro (h a (by simp)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

def dischargePattern : Pattern :=
  .neg (.and (.var 1) (.neg (.neg (.and (.neg (.and (.neg (.var 0)) (.var 1))) (.neg (.var 0))))))

theorem discharge {L a c} (hc : Derives L c) (h : Derives L (.neg (.conj (.neg a) c))) :
    Derives L a := by
  let σ : Nat → Form := fun n => if n = 0 then a else c
  have taut : ∀ v, dischargePattern.eval v := by
    intro v
    change ¬(v 1 ∧ ¬ (¬ ((¬(¬ v 0 ∧ v 1)) ∧ ¬v 0)))
    exact fun ⟨vc,no⟩ => no (fun ⟨f,na⟩ => f ⟨na,vc⟩)
  have K : Derives L (c.imp ((Form.neg (.conj (.neg a) c)).imp a)) :=
    Derives.basic (Base.taut dischargePattern σ taut)
  exact .mp h (.mp hc K)

/-- No B-completeness theorem is imported/assumed as an axiom here. This
is the precise upstream statement which finite R-consistency needs. -/
def BundledCompleteness.{u} : Prop := ∀ f : Form, (¬ B (.neg f)) →
  ∃ (M : Model.{u}) (p : Occ M), Holds M f p

/-- R103.9 finite stage: only the original bundled completeness theorem is
taken as an explicit prerequisite. All R constraints become global via
the *theorem-level* rules. -/
theorem finite_global_models {a : Form} (bc : BundledCompleteness.{u}) (unproved : ¬ R a)
    (xs : List Form) (theorems : ∀ x ∈ xs, R x) :
    ∃ (M : Model.{u}) (p : Occ M), (¬ Holds M a p) ∧
      ∀ x ∈ xs, ∀ q : Occ M, Holds M x q := by
  let c := Form.allOf (xs.map glob)
  have rc : R c := allOf_derivable _ (by
    intro t ht; obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
    exact glob_derivable (theorems f hf))
  obtain ⟨M,p,hide,gl⟩ := bc (.conj (.neg a) c) (fun no => unproved (discharge rc (base_in_R no)))
  exact ⟨M,p,hide,fun x hx => (glob_spec p x).1 ((holds_allOf (xs.map glob) p).1 gl _ (List.mem_map_of_mem hx))⟩

/-- Stronger than merely recording a sequence of increasingly long model
promises: the same local counterexample is present at every index, while
every R theorem is eventually true everywhere. This supplies ω-many actual
input structures for one nonprincipal ultraproduct. -/
theorem finite_stage_sequence {a : Form} (bc : BundledCompleteness.{u}) (unproved : ¬ R a) :
    ∃ M : Nat → Model.{u}, ∃ w : ∀ n, Occ (M n),
      (∀ n, ¬ Holds (M n) a (w n)) ∧
      ∀ f, R f → ∃ N, ∀ n, N ≤ n → ∀ p : Occ (M n), Holds (M n) f p := by
  classical
  let tests := fun n => ((List.range (n+1)).map formulaAt).filter (fun f => decide (R f))
  have both (n) := finite_global_models bc unproved (tests n) (fun f hf =>
    of_decide_eq_true (List.mem_filter.mp hf).2)
  let M := fun n => (both n).choose
  let w := fun n => (both n).choose_spec.choose
  refine ⟨M,w,fun n => (both n).choose_spec.choose_spec.1,?_⟩
  intro f rf
  obtain ⟨k,rfl⟩ := formulaAt_surjective f
  exact ⟨k,fun n le => (both n).choose_spec.choose_spec.2 _
    (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩,decide_eq_true rf⟩)⟩

end Ockhamist.Reynolds

