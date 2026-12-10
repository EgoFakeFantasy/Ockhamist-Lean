import Ockhamist.PreNode

namespace Ockhamist.Construction
open Canonical Temporal
universe u
variable {M : Model.{u}}

structure Mark (h : M.tree.Hist) (i : TimeIndex M) (x : M.tree.Moment) (r : Occ M) : Prop where
  here : r.x=x
  parameter : idx r=i
  guard : ∃ y, h.val y ∧ r.h.val y ∧ Strict (node x) (node y)

structure LimitPath (h : M.tree.Hist) (D : Node M) : Prop where
  upper : HistUpper h D
  above : ∀ N, Strict N D → ∃ y, h.val y ∧ Strict N (node y)

theorem path_of_lub (sat : DomainSaturated M) {h : M.tree.Hist} {D : Node M} (lub : HistLub h D) :
    LimitPath h D := by
  classical
  refine ⟨lub.1,fun N low => ?_⟩
  apply Classical.byContradiction; intro no
  apply low.2; apply lub.2
  intro x hx
  rcases past_node_linear sat (lub.1 x hx) low.1 with xn|nx
  · exact xn
  · exact Classical.byContradiction (fun notLe => no ⟨x,hx,nx,notLe⟩)

theorem mark_at_guard (sat : DomainSaturated M) {h : M.tree.Hist} {D : Node M} (path : LimitPath h D)
    (base : Occ M) (rank : node base.x=D) {x y : M.tree.Moment} (hx : h.val x) (hy : h.val y)
    (xy : Strict (node x) (node y)) :
    ∃ r, Mark h (idx base) x r ∧ r.h.val y := by
  obtain ⟨g,gy,gi⟩ := component_at sat base y (rank ▸ path.upper y hy)
  have mem : g.h.val y := gy ▸ g.through
  have lt := time_if_strict sat hx hy xy
  let r : Occ M := ⟨x,g.h,g.allowed,ancestor_mem g.h lt mem⟩
  exact ⟨r,⟨rfl,(idx_history (show r.h=g.h from rfl)).trans gi,y,hy,mem,xy⟩,mem⟩

theorem mark_exists (sat : DomainSaturated M) {h : M.tree.Hist} {D : Node M} (path : LimitPath h D)
    (base : Occ M) (rank : node base.x=D) {x} (hx : h.val x) (xd : Strict (node x) D) :
    ∃ r, Mark h (idx base) x r := by
  obtain ⟨y,hy,xy⟩ := path.above _ xd
  obtain ⟨r,m,_⟩ := mark_at_guard sat path base rank hx hy xy
  exact ⟨r,m⟩

theorem mark_unique (sat : DomainSaturated M) {h : M.tree.Hist} {i x} {r s : Occ M}
    (a : Mark h i x r) (b : Mark h i x s) : SameType r s := by
  obtain ⟨y,hy,ry,up⟩ := a.guard
  obtain ⟨z,hz,sz,up'⟩ := b.guard
  have compare (v) (rv : r.h.val v) (sv : s.h.val v) (xv : Strict (node x) (node v)) : SameType r s := by
    let p : Occ M := ⟨v,r.h,r.allowed,rv⟩
    let q : Occ M := ⟨v,s.h,s.allowed,sv⟩
    have pi : idx p = idx q := (idx_history (show p.h=r.h from rfl)).trans
      (a.parameter.trans (b.parameter.symm.trans (idx_history (show s.h=q.h from rfl))))
    exact pre_node_agrees (p:=p) (q:=q) sat rfl pi (a.here.trans b.here.symm) rfl rfl (a.here ▸ xv)
  rcases h.property.1 hy hz with rfl|yz|zy
  · exact compare _ ry sz up
  · exact compare _ ry (ancestor_mem s.h yz sz) up
  · exact compare _ (ancestor_mem r.h zy ry) sz up'

theorem typetrans {p q r : Occ M} (a : SameType p q) (b : SameType q r) : SameType p r :=
  fun f => (a f).trans (b f)

theorem realize_behind (sat : DomainSaturated M) {q g : Occ M} (fg : Flow q g) :
    ∃ p, p.later g ∧ SameType p q := by
  obtain ⟨p,pg,pq⟩ := (exact_image sat .p g (theory q)).1 ((typeRel_future_past sat _ _).1 fg)
  exact ⟨p,pg,(theory_eq_iff _ _).1 pq⟩

/-- Actual marked pre-boundary prefix realizes every type of the fixed
component strictly below the receiver; the chosen source history passes
through the marked physical point. -/
theorem mark_range (sat : DomainSaturated M) {h : M.tree.Hist} {D : Node M} (path : LimitPath h D)
    (base q : Occ M) (bd : node base.x=D) (qi : idx q=idx base) (qd : Strict (node q.x) D) :
    ∃ x, h.val x ∧ ∃ r, Mark h (idx base) x r ∧ SameType r q := by
  obtain ⟨y,hy,qy⟩ := path.above _ qd
  obtain ⟨g,gy,gi⟩ := component_at sat base y (bd ▸ path.upper y hy)
  have my : g.h.val y := gy ▸ g.through
  have fg := flow_strict sat (qi.trans gi.symm) (gy ▸ qy)
  obtain ⟨r,rg,rq⟩ := realize_behind sat fg
  have ry : M.tree.lt r.x y := gy ▸ rg.2
  have rset := (node_colour sat (type_colour rq))
  exact ⟨r.x,ancestor_mem h ry hy,r,⟨rfl,(idx_history rg.1).trans gi,y,hy,
    rg.1 ▸ my,rset ▸ qy⟩,rq⟩

theorem mark_past (sat : DomainSaturated M) {h : M.tree.Hist} {i x r} (m : Mark h i x r)
    (hx : h.val x) (q : Occ M) (qr : Flow q r) :
    ∃ z, h.val z ∧ M.tree.lt z x ∧ ∃ s, Mark h i z s ∧ SameType s q := by
  obtain ⟨y,hy,ry,up⟩ := m.guard
  obtain ⟨s,sr,sq⟩ := realize_behind sat qr
  have sx : M.tree.lt s.x x := m.here ▸ sr.2
  exact ⟨s.x,ancestor_mem h sx hx,sx,s,⟨rfl,(idx_history sr.1).trans m.parameter,
    y,hy,sr.1 ▸ ry,le_lt (time_sub sat sx) up⟩,sq⟩

theorem mark_future (sat : DomainSaturated M) {h : M.tree.Hist} {D : Node M} (path : LimitPath h D)
    (base : Occ M) (bd : node base.x=D) {x r} (m : Mark h (idx base) x r) (hx : h.val x)
    (q : Occ M) (rq : Flow r q) (qd : Strict (node q.x) D) :
    ∃ z, h.val z ∧ M.tree.lt x z ∧ ∃ s, Mark h (idx base) z s ∧ SameType s q := by
  obtain ⟨y,hy,qy⟩ := path.above _ qd
  have xn : Sub (node x) (node q.x) := m.here ▸ (flow_rank sat rq).2
  obtain ⟨g,mg,gy⟩ := mark_at_guard sat path base bd hx hy (le_lt xn qy)
  have gr := mark_unique sat mg m
  obtain ⟨s,gs,sq⟩ := flow_image sat (flow_of_same (type_sym gr) (type_refl q) rq)
  have sy : Strict (node s.x) (node y) := node_colour sat (type_colour sq) ▸ qy
  have yg : s.h.val y := gs.1 ▸ gy
  have lt := time_if_strict sat s.through yg sy
  exact ⟨s.x,ancestor_mem h lt hy,mg.here ▸ gs.2,s,⟨rfl,(idx_history gs.1).symm.trans mg.parameter,
    y,hy,yg,sy⟩,sq⟩

/-- Positive-time direction between any two independently marked points.
The proof uses ONE common higher guard and one source history, not two
unrelated modal witnesses. -/
theorem mark_forward (sat : DomainSaturated M) {h : M.tree.Hist} {D : Node M} (path : LimitPath h D)
    (base : Occ M) (bd : node base.x=D) {x z r s} (mx : Mark h (idx base) x r)
    (mz : Mark h (idx base) z s) (hz : h.val z) (xz : M.tree.lt x z) : Flow r s := by
  obtain ⟨y,hy,_,zy⟩ := mz.guard
  obtain ⟨v,mv,vhy⟩ := mark_at_guard sat path base bd hz hy zy
  have vx : v.h.val x := ancestor_mem v.h (mv.here ▸ xz) v.through
  let w : Occ M := ⟨x,v.h,v.allowed,vx⟩
  have mw : Mark h (idx base) x w := ⟨rfl,(idx_history (show w.h=v.h from rfl)).trans mv.parameter,
    y,hy,vhy,le_lt (time_sub sat xz) zy⟩
  exact flow_of_same (mark_unique sat mw mx) (mark_unique sat mv mz) (real_flow (show w.later v from ⟨rfl,mv.here ▸ xz⟩))

end Ockhamist.Construction

