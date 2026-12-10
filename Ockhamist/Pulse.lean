import Ockhamist.Tracks

namespace Ockhamist.Construction
open Canonical Temporal Cut Restart
universe u v
variable {M : Model.{u}} {T : Tree.{v}}

/-- Labelling of a real initial-core segment. Every colour occurs strictly
earlier on its own line. The finite pure segment deliberately does not
promise a later witness. -/
structure Pulse (h : T.Hist) (org : T.Moment → M.tree.Moment) (u : Occ M) where
  lab : Line h → Occ M
  here : ∀x, (lab x).x=org x.val
  core : ∀x, Core u (lab x)
  past : ∀(x : Line h) q, Core u q → ∃ y : Line h, T.lt y.val x.val ∧ SameType (lab y) q

def Pulse.Fair {h : T.Hist} {org : T.Moment → M.tree.Moment} {u : Occ M}
    (p : Pulse h org u) := ∀(x : Line h) q, Core u q → ∃y : Line h, T.lt x.val y.val ∧ SameType (p.lab y) q

theorem core_rank (sat : DomainSaturated M) {p q : Occ M} (c : Core p q) :
    node q.x=node p.x :=
  (node_iff sat).2 ⟨(sub_iff sat).1 (flow_rank sat c.2).2,(sub_iff sat).1 (flow_rank sat c.1).2⟩

namespace Entry
variable (e : Entry M)

abbrev orgP (p : Pt e.restart) : M.tree.Moment := (origin p).val

theorem route_rank (s : Nat → e.restart.K) (p : Pt e.restart) (hp : Route s p) :
    node (e.orgP p) = e.rank := by
  induction p generalizing s with
  | here x => exact (s 0).property.2 x hp
  | next j p ih => exact ih _ hp.2

theorem colour_before_key (k : e.restart.K) (x : e.core.point) (hx : k.val.val x) (q : Occ M)
    (rank : node q.x=e.rank) :
    ∃ y : e.core.point, k.val.val y ∧ e.core.frame.lt y x ∧ ColourEq q.x y.val := by
  obtain ⟨y,lt,col⟩ := core_colours_before e.sat e.w e.cyclic x q rank
  exact ⟨y,ancestor_mem k.val lt hx,lt,col⟩

theorem route_colour_past (q : Occ M) (rank : node q.x=e.rank)
    (s : Nat → e.restart.K) (p : Pt e.restart) (hp : Route s p) :
    ∃ y, Route s y ∧ Lt e.restart y p ∧ ColourEq q.x (e.orgP y) := by
  induction p generalizing s with
  | here x =>
    obtain ⟨y,hy,lt,col⟩ := e.colour_before_key (s 0) x hp q rank
    exact ⟨.here y,hy,.internal lt,col⟩
  | next k p ih =>
    obtain ⟨y,hy,lt,col⟩ := ih _ hp.2
    exact ⟨.next k y,⟨hp.1,hy⟩,.deeper k lt,col⟩

/-- Even a point with no internal future visits every colour strictly
later on the next *whole* pure segment of this very same stream. -/
theorem route_colour_future (q : Occ M) (rank : node q.x=e.rank)
    (s : Nat → e.restart.K) (p : Pt e.restart) (hp : Route s p) :
    ∃ y, Route s y ∧ Lt e.restart p y ∧ ColourEq q.x (e.orgP y) := by
  induction p generalizing s with
  | here x =>
    obtain ⟨z,hz⟩ := Attachment.hist_nonempty e.core.nonempty (s 1).val
    obtain ⟨y,hy,_,col⟩ := e.colour_before_key (s 1) z hz q rank
    exact ⟨.next (s 0) (.here y),⟨rfl,hy⟩,.enter hp,col⟩
  | next k p ih =>
    obtain ⟨y,hy,lt,col⟩ := ih _ hp.2
    exact ⟨.next k y,⟨hp.1,hy⟩,.deeper k lt,col⟩

/-- Read a pure segment by its physical colours in the requested initial
kernel. The parameter is the eventual terminal parameter, NOT hard-wired
to the entry witness. -/
noncomputable def purePulse (u : Occ M) (ini : Initial u) (rn : node u.x=e.rank) (k : e.restart.K) :
    Pulse k.val (fun x => x.val) u := by
  let yes (x : Line k.val) := cap_at_colour e.sat u ini x.val.val ((k.property.2 _ x.property).trans rn.symm)
  let lab (x : Line k.val) := (yes x).choose
  refine ⟨lab,fun x => (yes x).choose_spec.1,fun x => (yes x).choose_spec.2,?_⟩
  intro x q cq
  obtain ⟨y,hy,lt,col⟩ := e.colour_before_key k x.val x.property q ((core_rank e.sat cq).trans rn)
  let p : Line k.val := ⟨y,hy⟩
  exact ⟨p,lt,core_unique e.sat (yes p).choose_spec.2 cq ((yes p).choose_spec.1 ▸ col.symm)⟩

noncomputable def streamPulse (u : Occ M) (ini : Initial u) (rn : node u.x=e.rank) (s : Nat → e.restart.K) :
    {p : Pulse (endlessHist s) e.orgP u // p.Fair} := by
  let yes (x : Line (endlessHist s)) := cap_at_colour e.sat u ini (e.orgP x.val)
    ((e.route_rank s x.val x.property).trans rn.symm)
  let lab (x : Line (endlessHist s)) := (yes x).choose
  have at_same (x : Line (endlessHist s)) (q : Occ M) (cq : Core u q)
      (col : ColourEq q.x (e.orgP x.val)) : SameType (lab x) q :=
    core_unique e.sat (yes x).choose_spec.2 cq ((yes x).choose_spec.1 ▸ col.symm)
  let p : Pulse (endlessHist s) e.orgP u := {
    lab := lab
    here := fun x => (yes x).choose_spec.1
    core := fun x => (yes x).choose_spec.2
    past := by
      intro x q cq
      obtain ⟨y,hy,lt,col⟩ := e.route_colour_past q ((core_rank e.sat cq).trans rn) s x.val x.property
      exact ⟨⟨y,hy⟩,lt,at_same ⟨y,hy⟩ q cq col⟩ }
  refine ⟨p,?_⟩
  intro x q cq
  obtain ⟨y,hy,lt,col⟩ := e.route_colour_future q ((core_rank e.sat cq).trans rn) s x.val x.property
  exact ⟨⟨y,hy⟩,lt,at_same ⟨y,hy⟩ q cq col⟩

end Entry
end Ockhamist.Construction

