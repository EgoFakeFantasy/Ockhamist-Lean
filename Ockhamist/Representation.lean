import Ockhamist.FullTree

namespace Ockhamist.Construction
open Canonical Temporal
universe u
variable {M : Model.{u}} (sat : DomainSaturated M)
    (lc : ∀p : Occ M,∀ c : Cycle,Holds M c.schema p) (seed : Occ M)

noncomputable def fullModel : Model.{u} where
  tree := (fullSystem sat lc seed).tree
  val n x := M.val n (orig sat lc seed x)
  allowed _ := True
  covering x := by
    obtain ⟨b,ok,h⟩ := M.covering (orig sat lc seed x)
    let q : Occ M := ⟨_,b,ok,h⟩
    obtain ⟨g,hg,_⟩ := full_current_onto sat lc seed x q rfl
    exact ⟨g,trivial,hg⟩

theorem really_full : (fullModel sat lc seed).Full := fun _=>trivial

noncomputable def whole (h : (fullModel sat lc seed).tree.Hist) :
    Σi, Track h (orig sat lc seed) i (fun _=>True) (fun _=>True) :=
  let yes := all_full_tracks sat lc seed h
  ⟨yes.choose,Classical.choice yes.choose_spec⟩

noncomputable def reading (p : Occ (fullModel sat lc seed)) : Occ M :=
  (whole sat lc seed p.h).2.lab ⟨p.x,p.through⟩

theorem reading_here (p : Occ (fullModel sat lc seed)) : (reading sat lc seed p).x=orig sat lc seed p.x :=
  (whole sat lc seed p.h).2.here _

theorem reading_forward {p r : Occ (fullModel sat lc seed)} (pr : p.later r) :
    Flow (reading sat lc seed p) (reading sat lc seed r) := by
  obtain ⟨x,h,ok,hx⟩ := p; obtain ⟨y,k,yes,hy⟩ := r
  obtain ⟨eq,xy⟩ := pr; cases eq
  exact (whole sat lc seed h).2.forward ⟨x,hx⟩ ⟨y,hy⟩ xy

theorem lift_future (p : Occ (fullModel sat lc seed)) (q : Occ M) (flow : Flow (reading sat lc seed p) q) :
    ∃r, p.later r ∧ SameType (reading sat lc seed r) q := by
  obtain ⟨z,lt,e⟩ := (whole sat lc seed p.h).2.future ⟨p.x,p.through⟩ q flow trivial
  exact ⟨⟨z.val,p.h,trivial,z.property⟩,⟨rfl,lt⟩,e⟩

theorem lift_past (p : Occ (fullModel sat lc seed)) (q : Occ M) (flow : Flow q (reading sat lc seed p)) :
    ∃r, r.later p ∧ SameType (reading sat lc seed r) q := by
  obtain ⟨z,lt,e⟩ := (whole sat lc seed p.h).2.past ⟨p.x,p.through⟩ q flow trivial
  exact ⟨⟨z.val,p.h,trivial,z.property⟩,⟨rfl,lt⟩,e⟩

theorem lift_current (x : (fullModel sat lc seed).tree.Moment) (q : Occ M) (atx : q.x=orig sat lc seed x) :
    ∃r : Occ (fullModel sat lc seed),r.x=x ∧ SameType (reading sat lc seed r) q := by
  obtain ⟨h,hx,yes⟩ := full_current_onto sat lc seed x q atx
  exact ⟨⟨x,h,trivial,hx⟩,rfl,yes _ _ (whole sat lc seed h).2⟩

/-- Same truth for the ENTIRE original finite language; the full-model
quantifier is over every extensional maximal chain, and F/P witnesses
remain on their original actual maximal history. -/
theorem truth (a : Form) (p : Occ (fullModel sat lc seed)) :
    Holds (fullModel sat lc seed) a p ↔ Holds M a (reading sat lc seed p) := by
  induction a generalizing p with
  | atom n => exact Iff.of_eq (congrArg (M.val n) (reading_here sat lc seed p).symm)
  | bot => exact Iff.rfl
  | neg a ih => exact not_congr (ih p)
  | conj a b ih ik => exact and_congr (ih p) (ik p)
  | future a ih =>
    constructor
    · rintro ⟨r,pr,yes⟩
      exact reading_forward sat lc seed pr a ((ih r).1 yes)
    · rintro ⟨q,pq,yes⟩
      obtain ⟨r,pr,eq⟩ := lift_future sat lc seed p q (real_flow pq)
      exact ⟨r,pr,(ih r).2 ((eq a).2 yes)⟩
  | past a ih =>
    constructor
    · rintro ⟨r,rp,yes⟩
      obtain ⟨q,qp,eq⟩ := realize_behind sat (reading_forward sat lc seed rp)
      exact ⟨q,qp,(eq a).2 ((ih r).1 yes)⟩
    · rintro ⟨q,qp,yes⟩
      obtain ⟨r,rp,eq⟩ := lift_past sat lc seed p q (real_flow qp)
      exact ⟨r,rp,(ih r).2 ((eq a).2 yes)⟩
  | dia a ih =>
    constructor
    · rintro ⟨r,pr,yes⟩
      have here := (reading_here sat lc seed p).trans ((congrArg (orig sat lc seed) pr).trans
        (reading_here sat lc seed r).symm)
      exact ⟨reading sat lc seed r,here,(ih r).1 yes⟩
    · rintro ⟨q,pq,yes⟩
      obtain ⟨r,rx,eq⟩ := lift_current sat lc seed p.x q (pq.symm.trans (reading_here sat lc seed p))
      exact ⟨r,rx.symm,(ih r).2 ((eq a).2 yes)⟩

/-- Every ORIGINAL evaluation is represented at its own old moment. -/
theorem old_faithful (q : Occ M) : ∃p : Occ (fullModel sat lc seed),p.x=.old q.x ∧
    ∀a, Holds (fullModel sat lc seed) a p ↔ Holds M a q := by
  obtain ⟨p,hit,eq⟩ := lift_current sat lc seed (.old q.x) q rfl
  exact ⟨p,hit,fun a => (truth sat lc seed a p).trans (eq a)⟩

include sat lc seed in
/-- The full representation theorem has NO assumed local/global geometry,
completeness interface, compactness, or lifting axiom. Its hypotheses are
an actual three-domain-saturated source, source-valid original finite LC
instances, and the source occurrence to represent. -/
theorem full_representation :
    ∃K : Model.{u}, K.Full ∧ ∃ f : Occ K → Occ M,
      (∀p a, Holds K a p ↔ Holds M a (f p)) ∧
      (∀q : Occ M,∃p : Occ K,SameType (f p) q) := by
  refine ⟨fullModel sat lc seed,really_full sat lc seed,reading sat lc seed,fun p a => truth sat lc seed a p,?_⟩
  intro q; obtain ⟨p,_,hit⟩ := lift_current sat lc seed (.old q.x) q rfl
  exact ⟨p,hit⟩

end Ockhamist.Construction

namespace Ockhamist.Reynolds
open Construction
universe u

/-- Formula-wise full completeness of original R from the published
BUNDLED completeness of original B. Only that precisely defined upstream
syntactic theorem remains assumed; full representation and source
saturation are constructed from scratch, not typeclass arguments. -/
theorem full_complete_from_bundled (bc : BundledCompleteness.{u}) (a : Form) :
    FullValid.{u} a → R a := by
  classical
  intro valid; apply Classical.byContradiction; intro no
  obtain ⟨M,d,sat,nd,global⟩ := saturated_source bc no
  have lc : ∀p : Occ M,∀c : Cycle,Holds M c.schema p := fun p c => global c.schema (.lc rfl c) p
  obtain ⟨p,_,yes⟩ := old_faithful sat lc d d
  exact nd ((yes a).1 (valid _ (really_full sat lc d) p))

end Ockhamist.Reynolds

