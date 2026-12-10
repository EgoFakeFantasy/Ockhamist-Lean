import Ockhamist.Cut

namespace Ockhamist.Cut.Anchors
open Canonical Construction
universe u
variable {M : Model.{u}} (A : Anchors M.tree)

def model : Model where
  tree := A.frame
  val n x := M.val n x.val
  allowed h := M.allowed (A.liftHist h)
  covering x := by
    obtain ⟨g,ok,hx⟩ := M.covering x.val
    have touch : A.Touch g := ⟨x,hx⟩
    exact ⟨A.restrict g touch,(Iff.of_eq (congrArg M.allowed (A.lift_restrict g touch))).2 ok,hx⟩

def label (p : Occ (A.model (M:=M))) : Occ M :=
  ⟨p.x.val,A.liftHist p.h,p.allowed,(A.lift_at p.h p.x).2 p.through⟩

def reflect (q : Occ M) (up : A.up q.x) : Occ A.model :=
  let x : A.point := ⟨q.x,up⟩
  let ok : A.Touch q.h := ⟨x,q.through⟩
  ⟨x,A.restrict q.h ok,(Iff.of_eq (congrArg M.allowed (A.lift_restrict q.h ok))).2 q.allowed,q.through⟩

theorem label_reflect (q : Occ M) (up : A.up q.x) : A.label (A.reflect q up) = q :=
  eq_of_occ rfl (A.lift_restrict q.h ⟨⟨q.x,up⟩,q.through⟩)

theorem lift_injective {g h : A.frame.Hist} (eq : A.liftHist g = A.liftHist h) : g=h :=
  Subtype.ext (funext (fun x => propext ((A.lift_at g x).symm.trans
    ((Iff.of_eq (congrArg (fun b : M.tree.Hist => b.val x.val) eq)).trans (A.lift_at h x)))))

theorem label_later (p q : Occ (A.model (M:=M))) : p.later q ↔ (A.label p).later (A.label q) :=
  ⟨fun h => ⟨congrArg A.liftHist h.1,h.2⟩,fun h => ⟨A.lift_injective h.1,h.2⟩⟩

theorem label_same (p q : Occ (A.model (M:=M))) : p.sameMoment q ↔ (A.label p).sameMoment (A.label q) :=
  ⟨congrArg Subtype.val,Subtype.ext⟩

/-- Original labels have *all* F and current-history witnesses; they have
exactly the P witnesses retained by the cut. No assertion that evaluating
P inside a truncated model gives the untruncated truth value. -/
theorem exact_label_image (d : Domain) (p : Occ (A.model (M:=M))) (q : Occ M) :
    (∃ r, d.reach p r ∧ A.label r=q) ↔ d.reach (A.label p) q ∧ A.up q.x := by
  constructor
  · rintro ⟨r,rel,rfl⟩
    exact ⟨by cases d with
              | f => exact (A.label_later p r).1 rel
              | p => exact (A.label_later r p).1 rel
              | c => exact (A.label_same p r).1 rel,r.x.property⟩
  · rintro ⟨rel,up⟩
    let r := A.reflect q up
    have eq : A.label r=q := A.label_reflect q up
    refine ⟨r,?_,eq⟩
    cases d with
    | f => exact (A.label_later p r).2 (eq ▸ rel)
    | p => exact (A.label_later r p).2 (eq ▸ rel)
    | c => exact (A.label_same p r).2 (eq ▸ rel)

theorem no_future_loss (p : Occ (A.model (M:=M))) (q : Occ M) (pq : (A.label p).later q) :
    ∃r, p.later r ∧ A.label r = q := (A.exact_label_image .f p q).2 ⟨pq,A.upward p.x.property pq.2⟩
theorem no_history_loss (p : Occ (A.model (M:=M))) (q : Occ M) (pq : (A.label p).sameMoment q) :
    ∃r, p.sameMoment r ∧ A.label r = q := (A.exact_label_image .c p q).2 ⟨pq,pq ▸ p.x.property⟩

end Ockhamist.Cut.Anchors

namespace Ockhamist.Construction
open Canonical Cut Temporal
universe u
variable {M : Model.{u}}

def cyclicAnchors (sat : DomainSaturated M) (t : Occ M) (cy : Before t.x t.x) : Anchors M.tree where
  picked a := M.tree.lt a t.x ∧ node a=node t.x
  chain := fun {_ _} h k => M.tree.pastLinear h.1 k.1
  ne := by
    obtain ⟨p,pt,tp⟩ := before_ancestor sat t t.x cy
    exact ⟨p.x,pt.2,(node_colour sat tp).symm⟩

theorem cyclic_inside (sat : DomainSaturated M) (t : Occ M) (cy : Before t.x t.x)
    {x} (up : (cyclicAnchors sat t cy).up x) : Sub (node t.x) (node x) := by
  obtain ⟨a,⟨_,same⟩,ax⟩ := up
  rw [←same]
  exact ax.elim (fun eq => eq ▸ le_refl _) (time_sub sat)

theorem cyclic_trace_range (sat : DomainSaturated M) (t : Occ M) (cy : Before t.x t.x)
    (h : M.tree.Hist) (touch : (cyclicAnchors sat t cy).Touch h) {x} (hx : h.val x) :
    (cyclicAnchors sat t cy).up x ↔ Sub (node t.x) (node x) := by
  let A := cyclicAnchors sat t cy
  refine ⟨cyclic_inside sat t cy,fun le => ?_⟩
  apply Classical.byContradiction; intro no
  have pre := A.touched_outside h touch hx no
  obtain ⟨a,ha⟩ := A.ne
  have at' : M.tree.lt a t.x := ha.1
  have xt := M.tree.trans (pre a ha) at'
  have eq := (node_iff sat).2 ⟨(sub_iff sat).1 (time_sub sat xt),(sub_iff sat).1 le⟩
  exact no (A.picked_up (show A.picked x from ⟨xt,eq⟩))

def strictAnchors (t : Occ M) (E : Node M)
    (above : ∃ y, t.h.val y ∧ Strict E (node y)) : Anchors M.tree where
  picked y := t.h.val y ∧ Strict E (node y)
  chain := fun {_ _} a b => t.h.property.1 a.1 b.1
  ne := above

theorem strict_inside (sat : DomainSaturated M) (t : Occ M) (E : Node M)
    (above : ∃ y, t.h.val y ∧ Strict E (node y)) {x} (h : (strictAnchors t E above).up x) :
    Strict E (node x) := by
  obtain ⟨a,⟨_,rank⟩,rfl|ax⟩ := h
  · exact rank
  · exact lt_le rank (time_sub sat ax)

theorem strict_trace_range (sat : DomainSaturated M) (t : Occ M) (E : Node M)
    (above : ∃ y, t.h.val y ∧ Strict E (node y)) (h : M.tree.Hist)
    (touch : (strictAnchors t E above).Touch h) {x} (hx : h.val x) :
    (strictAnchors t E above).up x ↔ Strict E (node x) := by
  let A := strictAnchors t E above
  refine ⟨strict_inside sat t E above,fun lt => ?_⟩
  apply Classical.byContradiction; intro no
  have pre := A.touched_outside h touch hx no
  obtain ⟨a,ha⟩ := A.ne
  have on : t.h.val x := ancestor_mem t.h (pre a ha) ha.1
  exact no (A.picked_up (show A.picked x from ⟨on,lt⟩))

end Ockhamist.Construction

