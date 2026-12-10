import Ockhamist.ProductSat

namespace Ockhamist.FO
open Foundation
universe u v

theorem maximal_comparable {T : Tree} (h : T.Hist) (x : T.Moment)
    (comp : ∀ y, h.val y → x = y ∨ T.lt x y ∨ T.lt y x) : h.val x := by
  let k := fun y => h.val y ∨ x = y
  apply h.property.2 k _ (fun _ h => .inl h) x (Or.inr rfl)
  intro p q hp hq
  rcases hp with hp | rfl <;> rcases hq with hq | rfl
  · exact h.property.1 hp hq
  · rcases comp p hp with e|a|a
    · exact .inl e.symm
    · exact .inr (.inr a)
    · exact .inr (.inl a)
  · exact comp _ hq
  · exact .inl rfl

/-- Reify a genuine legal bundle; no chains are added when moving a factor
into the two-sorted language. -/
def reify (M : Model) : Presentation where
  tree := M.tree
  H := { b : M.tree.Hist // M.allowed b }
  val := M.val
  incidence x b := b.val.val x
  chain b := b.val.property.1
  maximal b := maximal_comparable b.val
  cover x := by obtain ⟨b,ok,h⟩ := M.covering x; exact ⟨⟨b,ok⟩,h⟩
  extensional b c h := Subtype.ext (Subtype.ext (funext (fun x => propext (h x))))

theorem reify_model (M : Model) : (reify M).model = M := by
  have eq : (fun h => ∃ b : (reify M).H, (reify M).history b = h) = M.allowed := by
    funext h; apply propext; constructor
    · rintro ⟨b,rfl⟩; exact b.property
    · intro a; exact ⟨⟨h,a⟩,Subtype.ext rfl⟩
  cases M with
  | mk tr val allowed cover =>
    unfold Presentation.model
    congr

/-- The universally closed open FO clause expresses global truth, not
truth of the translated formula at nonincident pairs. -/
def validityClause (f : Form) : Formula 1 1 := (Formula.inc 0 0).imp (translate f 0 0)

theorem global_uniform (P : Presentation) (f : Form) :
    Uniform (underlying P) (validityClause f) ↔ ∀ q : Occ P.model, Holds P.model f q := by
  constructor
  · intro H q; obtain ⟨b,hit,e⟩ := P.onto_occ q
    let t : Fin 1 → (underlying P).T := fun _ => q.x
    let k : Fin 1 → (underlying P).H := fun _ => b
    have eval := (eval_imp (underlying P) (Formula.inc 0 0) (translate f 0 0) t k).1 (H t k) hit
    exact e ▸ (translate_spec P f 0 0 t k hit).1 ((underlying_eval _ _ _).1 eval)
  · intro H t k
    apply (eval_imp _ _ _ t k).2
    intro hit
    exact (underlying_eval _ _ _).2 ((translate_spec P f 0 0 t k hit).2 (H _))

/-- One and the same saturated legal bundled model witnesses the failed
formula and validates every original R theorem at every actual occurrence. -/
theorem reassembled_source {a : Form} (A : Nat → Presentation.{u,v})
    (t : ∀ n,(A n).tree.Moment) (b : ∀ n,(A n).H) (hit : ∀ n,(A n).incidence (t n) (b n))
    (neg : ∀ n, ¬ Holds (A n).model a ((A n).occ (t n) (b n) (hit n)))
    (event : ∀ f, Reynolds.R f → ∃ N, ∀ n, N ≤ n → ∀ q : Occ (A n).model, Holds (A n).model f q) :
    ∃ (M : Model.{u}) (d : Occ M), DomainSaturated M ∧ ¬ Holds M a d ∧
      ∀ f, Reynolds.R f → ∀ q : Occ M, Holds M f q := by
  let U := freeUltra
  let Q := ultraPresentation U A t b
  let x : Q.tree.Moment := pack U t
  let k : Q.H := pack U b
  have hk : Q.incidence x k := (binary_pack_iff (U:=U) (fun n => (A n).incidence) t b).2
    (U.up U.top (fun n _ => hit n))
  refine ⟨Q.model,Q.occ x k hk,domain_saturated_of_FO (ultra_twoSortSat U A t b),?_,?_⟩
  · let φ := translate (m:=1) (h:=1) (Form.neg a) 0 0
    have each (n) : Realize (A n) φ (one (t n)) (one (b n)) :=
      (translate_spec (A n) (.neg a) 0 0 (one (t n)) (one (b n)) (hit n)).2 (neg n)
    have all := (presentation_los U A t b φ (one t) (one b)).2 (U.up U.top (fun n _ => each n))
    exact (translate_spec Q (.neg a) 0 0 (one x) (one k) hk).1 all
  · intro f rf
    obtain ⟨N,hN⟩ := event f rf
    exact (global_uniform Q f).1 (transfer_uniform U (fun n => underlying (A n)) t b _
      (U.up (U.tail N) (fun n hn => (global_uniform (A n) f).2 (hN n hn))))

end Ockhamist.FO

namespace Ockhamist.Reynolds
open FO

/-- R103 modal source theorem, relative solely to the original bundled base
completeness theorem. No source, first-order compactness/saturation, choice
of artificial history witnesses, or ultrafilter is an input hypothesis. -/
theorem saturated_source {a : Form} (bc : BundledCompleteness.{u}) (no : ¬ R a) :
    ∃ (M : Model.{u}) (d : Occ M), DomainSaturated M ∧ ¬ Holds M a d ∧
      ∀ f, R f → ∀ q : Occ M, Holds M f q := by
  classical
  obtain ⟨M,w,nw,ev⟩ := finite_stage_sequence bc no
  let A := fun n => reify (M n)
  have re (n) : (A n).model = M n := reify_model _
  have pair (n) : ∃ p : Occ (A n).model, ¬ Holds (A n).model a p := by
    rw [re n]; exact ⟨w n,nw n⟩
  let z := fun n => (pair n).choose
  have represent (n) := (A n).onto_occ (z n)
  let b := fun n => (represent n).choose
  let hit := fun n => (represent n).choose_spec.choose
  apply reassembled_source A (fun n => (z n).x) b hit
  · intro n
    have e := (represent n).choose_spec.choose_spec
    exact (Iff.of_eq (congrArg (fun p => ¬ Holds (A n).model a p) e)).2 (pair n).choose_spec
  · intro f rf
    obtain ⟨N,hN⟩ := ev f rf
    refine ⟨N,fun n hn => ?_⟩; rw [re n]; exact hN n hn

end Ockhamist.Reynolds


