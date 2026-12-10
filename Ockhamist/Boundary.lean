import Ockhamist.Marks

namespace Ockhamist.Construction
open Canonical Temporal
universe u
variable {M : Model.{u}}

/-- A pre-boundary point carries its independent guarded label. Points
actually in the terminal node carry their unique same-colour initial type. -/
inductive Boundary (h : M.tree.Hist) (u : Occ M) (x : M.tree.Moment) (r : Occ M) : Prop where
  | below : Mark h (idx u) x r → Boundary h u x r
  | cap : r.x=x → node x=node u.x → Core u r → Boundary h u x r

theorem Boundary.here {h : M.tree.Hist} {u x r} (a : Boundary h u x r) : r.x=x := by
  cases a with | below m => exact m.here | cap e _ _ => exact e

theorem Boundary.idx_eq (sat : DomainSaturated M) {h : M.tree.Hist} {u x r}
    (a : Boundary h u x r) : idx r=idx u := by
  cases a with | below m => exact m.parameter | cap _ _ c => exact (flow_rank sat c.1).1.symm

theorem mark_low {h : M.tree.Hist} {u x r} (up : HistUpper h (node u.x)) (m : Mark h (idx u) x r) :
    Strict (node x) (node u.x) := by
  obtain ⟨y,hy,_,s⟩ := m.guard; exact lt_le s (up _ hy)

theorem cyc_of_initial (sat : DomainSaturated M) (u : Occ M) (initial : Initial u) : Before u.x u.x := by
  obtain ⟨y,uy,e⟩ := flow_image sat initial.loop
  exact ⟨u,y,ColourEq.refl _,uy,type_colour e⟩

theorem before_in_cyclic (sat : DomainSaturated M) {u x y : M.tree.Moment} (cy : Before (M:=M) u u)
    (xv : node x=node (M:=M) u) (yv : node y=node u) : Before x y :=
  before_pre sat (pre_before sat ((node_iff sat).1 xv).1 cy) ((node_iff sat).1 yv).2

theorem cap_at_colour (sat : DomainSaturated M) (u : Occ M) (inu : Initial u) (x : M.tree.Moment)
    (eq : node x=node u.x) : ∃ r, r.x=x ∧ Core u r := by
  obtain ⟨g,ok,hx⟩ := M.covering x
  let q : Occ M := ⟨x,g,ok,hx⟩
  obtain ⟨a,_,colour,core⟩ := inu.all_colours q eq
  obtain ⟨r,rx,ra⟩ := realize_colour sat a x colour.symm
  exact ⟨r,rx,flow_of_same (type_refl u) (type_sym ra) core.1,flow_of_same (type_sym ra) (type_refl u) core.2⟩

theorem boundary_total (sat : DomainSaturated M) {h : M.tree.Hist} (u : Occ M) (inu : Initial u)
    (path : LimitPath h (node u.x)) {x} (hx : h.val x) : ∃ r, Boundary h u x r := by
  classical
  by_cases back : Sub (node u.x) (node x)
  · have eq := (node_iff sat).2 ⟨(sub_iff sat).1 (path.upper _ hx),(sub_iff sat).1 back⟩
    obtain ⟨r,rx,c⟩ := cap_at_colour sat u inu x eq
    exact ⟨r,.cap rx eq c⟩
  · obtain ⟨r,m⟩ := mark_exists sat path u rfl hx ⟨path.upper x hx,back⟩
    exact ⟨r,.below m⟩

theorem boundary_unique (sat : DomainSaturated M) {h : M.tree.Hist} {u x r s}
    (path : LimitPath h (node u.x)) (a : Boundary h u x r) (b : Boundary h u x s) : SameType r s := by
  cases a with
  | below m => cases b with
    | below n => exact mark_unique sat m n
    | cap _ eq _ => exact ((mark_low path.upper m).2 (eq ▸ le_refl _)).elim
  | cap rx eq c => cases b with
    | below n => exact ((mark_low path.upper n).2 (eq ▸ le_refl _)).elim
    | cap sx _ d => exact core_unique sat c d ((rx.trans sx.symm) ▸ ColourEq.refl _)

theorem bound_flow (sat : DomainSaturated M) {h : M.tree.Hist} {u x z r s}
    (path : LimitPath h (node u.x)) (mx : Boundary h u x r) (mz : Boundary h u z s)
    (hz : h.val z) (xz : M.tree.lt x z) : Flow r s := by
  cases mx with
  | below m => cases mz with
    | below n => exact mark_forward sat path u rfl m n hz xz
    | cap sz nd c =>
      have nr : node r.x=node x := congrArg node m.here
      have ns : node s.x=node u.x := (congrArg node sz).trans nd
      exact flow_strict sat (m.parameter.trans (flow_rank sat c.1).1) (by rw [nr,ns]; exact mark_low path.upper m)
  | cap rx eq c => cases mz with
    | below n => exact ((mark_low path.upper n).2 (eq ▸ time_sub sat xz)).elim
    | cap _ _ d => exact flow_trans c.2 d.1

theorem bound_future_below (sat : DomainSaturated M) {h : M.tree.Hist} {u x r}
    (path : LimitPath h (node u.x)) (mx : Boundary h u x r) (hx : h.val x) (q : Occ M)
    (rq : Flow r q) (qd : Strict (node q.x) (node u.x)) :
    ∃ z, h.val z ∧ M.tree.lt x z ∧ ∃ s, Boundary h u z s ∧ SameType s q := by
  cases mx with
  | below m =>
    obtain ⟨z,hz,xz,s,ms,eq⟩ := mark_future sat path u rfl m hx q rq qd
    exact ⟨z,hz,xz,s,.below ms,eq⟩
  | cap _ _ c => exact (qd.2 (flow_rank sat (flow_trans c.1 rq)).2).elim

/-- Every core type is actually realized strictly before ANY attained
boundary moment. This is what pays old boundary points' strict past. -/
theorem realize_core_below (sat : DomainSaturated M) {h : M.tree.Hist} (u : Occ M) (inu : Initial u)
    {x} (hx : h.val x) (xd : node x=node u.x) (q : Occ M) (cq : Core u q) :
    ∃ z, h.val z ∧ M.tree.lt z x ∧ ∃ s, Boundary h u z s ∧ SameType s q := by
  have qd := (node_iff sat).2 ⟨(sub_iff sat).1 (flow_rank sat cq.2).2,
                                (sub_iff sat).1 (flow_rank sat cq.1).2⟩
  obtain ⟨g,ok,gx⟩ := M.covering x
  let p : Occ M := ⟨x,g,ok,gx⟩
  obtain ⟨a,ax,qa⟩ := before_ancestor sat p q.x (before_in_cyclic sat (cyc_of_initial sat u inu) qd xd)
  obtain ⟨s,sa,sq⟩ := realize_colour sat q a.x qa
  have ac : Core u s := ⟨flow_of_same (type_refl u) (type_sym sq) cq.1,flow_of_same (type_sym sq) (type_refl u) cq.2⟩
  exact ⟨a.x,ancestor_mem h ax.2 hx,ax.2,s,.cap sa ((node_colour sat qa).symm.trans qd) ac,sq⟩

theorem bound_past (sat : DomainSaturated M) {h : M.tree.Hist} {u x r} (inu : Initial u)
    (path : LimitPath h (node u.x)) (mx : Boundary h u x r) (hx : h.val x) (q : Occ M) (qr : Flow q r) :
    ∃ z, h.val z ∧ M.tree.lt z x ∧ ∃ s, Boundary h u z s ∧ SameType s q := by
  cases mx with
  | below m =>
    obtain ⟨z,hz,zx,s,ms,eq⟩ := mark_past sat m hx q qr
    exact ⟨z,hz,zx,s,.below ms,eq⟩
  | cap _ xd c =>
    obtain ⟨qi,rank|core⟩ := (inu.all_past q).1 (flow_trans qr c.2)
    · obtain ⟨z,hz,s,ms,eq⟩ := mark_range sat path u q rfl qi rank
      have nz : node z=node q.x := (congrArg node ms.here).symm.trans (node_colour sat (type_colour eq))
      have zx := time_if_strict sat hz hx (show Strict (node z) (node x) from by rw [nz,xd]; exact rank)
      exact ⟨z,hz,zx,s,.below ms,eq⟩
    · exact realize_core_below sat u inu hx xd q core

end Ockhamist.Construction

