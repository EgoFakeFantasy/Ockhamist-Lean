import Ockhamist.Acceptance

/-! # Compactness at one actual moment–history pair

The indexing set of formulas is countable because the original language has
atoms numbered by natural numbers and finitary syntax. The premise set
itself is an arbitrary predicate: no effective presentation or decision
procedure for membership is assumed. The ultraproduct gives a saturated
legal bundle, not a full tree. All finite LC instances survive globally;
the previously proved full reconstruction then preserves the entire type
of one and the same designated occurrence. -/
namespace Ockhamist.Native
open Foundation FO
universe u v

/-- Satisfiability of *all* the premises at one point on one actual
maximal history of one bare tree. Valuations depend only on the point. -/
def ActualSatisfiable.{w} (Γ : Fm → Prop) : Prop :=
  ∃ (T : Tree.{w}) (V : Nat → T.Moment → Prop) (h : T.Hist) (x : T.Moment),
    h.val x ∧ ∀ a,Γ a → Actual T V a h x

/-- A single incident time/history pair realizes the entire designated type.
The source is legal, saturated for all three modal domains, and validates
*every* original R theorem globally, not just the finite LC instances. -/
theorem saturated_source_of_full_factors (Γ : Fm → Prop)
    (A : Nat → Presentation.{u,v}) (t : ∀n,(A n).tree.Moment) (b : ∀n,(A n).H)
    (hit : ∀n,(A n).incidence (t n) (b n))
    (approx : ∀a,Γ a → ∃k,∀n,k≤n → Sat a ((A n).occ (t n) (b n) (hit n)))
    (fullA : ∀n,(A n).model.Full) :
    ∃ (M : Model.{u}) (d : Occ M), DomainSaturated M ∧
      (∀a,Γ a → Sat a d) ∧ ∀a,R a → ∀p : Occ M,Sat a p := by
  let U := freeUltra
  let Q := ultraPresentation U A t b
  let x : Q.tree.Moment := pack U t
  let h : Q.H := pack U b
  have inc : Q.incidence x h :=
    (binary_pack_iff (U:=U) (fun n=>(A n).incidence) t b).2 (U.up U.top (fun n _=>hit n))
  let d := Q.occ x h inc
  have realizes (a : Fm) (ha : Γ a) : Sat a d := by
    obtain ⟨k,hk⟩ := approx a ha
    let ψ := translate (m:=1) (h:=1) a.tr 0 0
    apply (translate_spec Q a.tr 0 0 (one x) (one h) inc).1
    apply (presentation_los U A t b ψ (one t) (one b)).2
    exact U.up (U.tail k) (fun n hn=>
      (translate_spec (A n) a.tr 0 0 (one (t n)) (one (b n)) (hit n)).2 (hk n hn))
  refine ⟨Q.model,d,domain_saturated_of_FO (ultra_twoSortSat U A t b),realizes,?_⟩
  intro a proof
  apply (global_uniform Q a.tr).1
  apply transfer_uniform U (fun n=>underlying (A n)) t b _
  exact U.up U.top (fun n _=>(global_uniform (A n) _).2 (sound proof (A n).model (fullA n)))

private theorem product_realization (Γ : Fm → Prop)
    (A : Nat → Presentation.{u,v}) (t : ∀n,(A n).tree.Moment) (b : ∀n,(A n).H)
    (hit : ∀n,(A n).incidence (t n) (b n))
    (approx : ∀a,Γ a → ∃k,∀n,k≤n → Sat a ((A n).occ (t n) (b n) (hit n)))
    (fullA : ∀n,(A n).model.Full) :
    ActualSatisfiable.{u} Γ := by
  obtain ⟨source,d,sat,realizes,all⟩ :=
    saturated_source_of_full_factors Γ A t b hit approx fullA
  have lc (p : Occ source) (c : Cycle) : Holds source c.schema p :=
    (quoted_cycle c p).1 (all (NativeCycle.quote c).schema (.lc rfl _) p)
  let M := Construction.fullModel sat lc d
  have full : M.Full := Construction.really_full sat lc d
  obtain ⟨p,_,faithful⟩ := Construction.old_faithful sat lc d d
  exact ⟨M.tree,M.val,p.h,p.x,p.through,fun a ha=>
    (actual_iff M full a p).2 ((faithful a.tr).2 (realizes a ha))⟩

/-- Full semantic compactness, not just compactness of a designated
history bundle or of a finite set of subformulas. -/
theorem actual_compactness (Γ : Fm → Prop) :
    ActualSatisfiable.{u} Γ ↔
      ∀ L : List Fm,(∀a,a∈L → Γ a) → ActualSatisfiable.{u} (fun a=>a∈L) := by
  constructor
  · rintro ⟨T,V,h,x,hx,holds⟩ L sub
    exact ⟨T,V,h,x,hx,fun a mem=>holds a (sub a mem)⟩
  · intro fs
    classical
    let frag (n : Nat) := ((List.range (n+1)).map Fm.nameAt).filter (fun a=>decide (Γ a))
    have each (n) : ActualSatisfiable.{u} (fun a=>a∈frag n) :=
      fs _ (fun a mem=>of_decide_eq_true (List.mem_filter.mp mem).2)
    have prep (n) : ∃ A : Presentation.{u,u}, ∃ x h, ∃ inc : A.incidence x h,
        A.model.Full ∧ ∀a,a∈frag n → Sat a (A.occ x h inc) := by
      obtain ⟨T,V,h,x,hx,v⟩ := each n
      let M := allHistories T V
      let q : Occ M := ⟨x,h,trivial,hx⟩
      have full : M.Full := fun _=>trivial
      let A := reify M
      have re : A.model=M := reify_model M
      have yes : ∃ q : Occ A.model,∀a,a∈frag n → Sat a q := by
        rw [re]; exact ⟨q,fun a mem=>(actual_iff M full a q).1 (v a mem)⟩
      obtain ⟨p,ok⟩ := yes
      obtain ⟨b,inc,e⟩ := A.onto_occ p
      exact ⟨A,p.x,b,inc,re ▸ full,fun a mem=>Eq.mpr (congrArg (Sat a) e) (ok a mem)⟩
    let A n := (prep n).choose
    let t n := (prep n).choose_spec.choose
    let b n := (prep n).choose_spec.choose_spec.choose
    let hit n := (prep n).choose_spec.choose_spec.choose_spec.choose
    have facts n := (prep n).choose_spec.choose_spec.choose_spec.choose_spec
    apply product_realization Γ A t b hit
    · intro a ha; obtain ⟨k,rfl⟩ := Fm.nameAt_onto a
      exact ⟨k,fun n le=>(facts n).2 _ (List.mem_filter.mpr
        ⟨List.mem_map_of_mem (List.mem_range.mpr (by omega)),decide_eq_true ha⟩)⟩
    · intro n; exact (facts n).1

end Ockhamist.Native
