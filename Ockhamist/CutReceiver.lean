import Ockhamist.CutLabels

namespace Ockhamist.Construction
open Temporal Canonical Cut
universe u
variable {M : Model.{u}}

/-- Every actual colour below the node of a component can be met at its
specific source moment, in that same component. -/
theorem component_at (sat : DomainSaturated M) (q : Occ M) (x : M.tree.Moment)
    (below : Sub (node x) (node q.x)) : ∃ p : Occ M, p.x=x ∧ idx p=idx q := by
  rcases (sub_iff sat).1 below with col|strict
  · obtain ⟨r,rx,rq⟩ := realize_colour sat q x col.symm
    exact ⟨r,rx,type_idx rq⟩
  · obtain ⟨a,aq,xa⟩ := before_ancestor sat q x strict
    obtain ⟨p,px,pa⟩ := realize_colour sat a x xa.symm
    exact ⟨p,px,(type_idx pa).trans (idx_history aq.1)⟩

/-- An arbitrary core point keeps an actual strictly earlier copy of each
entry colour INSIDE the same core, even if the core has no first point. -/
theorem core_colours_before (sat : DomainSaturated M) (t : Occ M) (cy : Before t.x t.x)
    (x : (cyclicAnchors sat t cy).point) (q : Occ M) (qn : node q.x=node t.x) :
    ∃ y : (cyclicAnchors sat t cy).point, M.tree.lt y.val x.val ∧ ColourEq q.x y.val := by
  let A := cyclicAnchors sat t cy
  obtain ⟨a,ha,ax⟩ := x.property
  have an : node a = node t.x := ha.2
  have at' : M.tree.lt a t.x := ha.1
  have pr := before_pre sat (pre_before sat ((node_iff sat).1 qn).1 cy) ((node_iff sat).1 an).2
  obtain ⟨g,ok,ga⟩ := M.covering a
  let p : Occ M := ⟨a,g,ok,ga⟩
  obtain ⟨r,ra,qr⟩ := before_ancestor sat p q.x pr
  have nr := (node_colour sat qr).symm.trans qn
  have yIn : A.picked r.x := ⟨M.tree.trans ra.2 at',nr⟩
  exact ⟨⟨r.x,A.picked_up yIn⟩,ax.elim (fun e => e ▸ ra.2) (M.tree.trans ra.2),qr⟩

/-- Every original type at or above E is actually present, as an ORIGINAL
label, on a good trace of the E-core. This is not inferred merely from the
fact that its colour is present. -/
theorem core_all_types (sat : DomainSaturated M) (t : Occ M) (cy : Before t.x t.x)
    (q : Occ M) (tq : Sub (node t.x) (node q.x)) :
    ∃ p : Occ ((cyclicAnchors sat t cy).model (M:=M)), SameType ((cyclicAnchors sat t cy).label p) q := by
  classical
  let A := cyclicAnchors sat t cy
  obtain ⟨a,pa⟩ := A.ne
  let x : A.point := ⟨a,A.picked_up pa⟩
  by_cases reverse : Sub (node q.x) (node t.x)
  · have qn := (node_iff sat).2 ⟨(sub_iff sat).1 reverse,(sub_iff sat).1 tq⟩
    obtain ⟨y,_,qy⟩ := core_colours_before sat t cy x q qn
    obtain ⟨r,ry,rq⟩ := realize_colour sat q y.val qy
    have hit : A.up r.x := ry ▸ y.property
    exact ⟨A.reflect r hit,(Iff.of_eq (congrArg (fun z => SameType z q) (A.label_reflect r hit))).2 rq⟩
  · have an : node a=node t.x := pa.2
    obtain ⟨p,px,same⟩ := component_at sat q a (an ▸ tq)
    have np : node p.x=node t.x := (congrArg node px).trans an
    have pq := flow_strict sat same (np ▸ (show Strict (node t.x) (node q.x) from ⟨tq,reverse⟩))
    obtain ⟨r,pr,rq⟩ := flow_image sat pq
    have hit : A.up r.x := A.upward (px ▸ x.property) pr.2
    exact ⟨A.reflect r hit,(Iff.of_eq (congrArg (fun z => SameType z q) (A.label_reflect r hit))).2 rq⟩

def CutUpper (A : Anchors M.tree) (h : A.frame.Hist) (N : Node M) :=
  ∀ x : A.point, h.val x → Sub (node x.val) N

/-- The common old prefix adds no new cofinal ranks. An omitted trace in
either kind of relative cut still receives the ACTUAL least cyclic node;
every strict lower node retained by the rank test is visited. -/
theorem cut_receiver (sat : DomainSaturated M) (A : Anchors M.tree) (h : A.frame.Hist)
    (bad : ¬ M.allowed (A.liftHist h)) (C : Node M → Prop)
    (range : ∀ x, (A.liftHist h).val x → (A.up x ↔ C (node x))) :
    ∃ t : Occ M, Before t.x t.x ∧ CutUpper A h (node t.x) ∧
      (∀ N, CutUpper A h N → Sub (node t.x) N) ∧
      ∀ N, Strict N (node t.x) → C N → ∃ x : A.point, h.val x ∧ node x.val=N := by
  let g := A.liftHist h
  obtain ⟨x,hx⟩ := Attachment.hist_nonempty A.nonempty h
  have gx : g.val x.val := (A.lift_at h x).2 hx
  obtain ⟨t,cy,⟨ub,least⟩,visit⟩ := omitted_receiver sat g bad ⟨x.val,gx⟩
  refine ⟨t,cy,fun y hy => ub _ ((A.lift_at h y).2 hy),?_,?_⟩
  · intro N un; apply least
    intro y hy
    classical
    by_cases up : A.up y
    · exact un ⟨y,up⟩ ((A.lift_at h ⟨y,up⟩).1 hy)
    · have py := A.touched_outside g (A.lift_touch h) hy up
      exact le_trans (time_sub sat (A.before_all py x.property)) (un x hx)
  · intro N low allowed
    obtain ⟨y,gy,eq⟩ := visit N low
    have up := (range y gy).2 (eq ▸ allowed)
    exact ⟨⟨y,up⟩,(A.lift_at h ⟨y,up⟩).1 gy,eq⟩

end Ockhamist.Construction

