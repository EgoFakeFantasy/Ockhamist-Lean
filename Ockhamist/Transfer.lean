import Ockhamist.PhysicalJoin

namespace Ockhamist.Construction
open Canonical Temporal Cut Restart
universe u v
variable {M : Model.{u}} {A T : Tree.{v}}

structure LineMap (h : T.Hist) (b : A.Hist) (org : T.Moment → M.tree.Moment)
    (ob : A.Moment → M.tree.Moment) where
  get : Line h → Line b
  onto : ∀ z, ∃ x, get x=z
  ord : ∀ x y, T.lt x.val y.val ↔ A.lt (get x).val (get y).val
  origin : ∀x, org x.val=ob (get x).val

namespace LineMap
variable {h : T.Hist} {b : A.Hist} {org : T.Moment → M.tree.Moment} {ob : A.Moment → M.tree.Moment}
    (F : LineMap h b org ob)
def lift {i lo hi} (t : Track b ob i lo hi) : Track h org i lo hi where
  lab x := t.lab (F.get x)
  here x := (t.here _).trans (F.origin x).symm
  index x := t.index _
  lower x := t.lower _
  forward x y xy := t.forward _ _ ((F.ord x y).1 xy)
  past := by
    intro x q fl low; obtain ⟨z,zx,eq⟩ := t.past _ q fl low
    obtain ⟨y,e⟩ := F.onto z
    exact ⟨y,(F.ord y x).2 (e ▸ zx),e ▸ eq⟩
  future := by
    intro x q fl high; obtain ⟨z,xz,eq⟩ := t.future _ q fl high
    obtain ⟨y,e⟩ := F.onto z
    exact ⟨y,(F.ord x y).2 (e ▸ xz),e ▸ eq⟩
  covers := by
    intro q qi l r; obtain ⟨z,eq⟩ := t.covers q qi l r
    obtain ⟨y,e⟩ := F.onto z
    exact ⟨y,e ▸ eq⟩

theorem lift_end {i lo hi} (t : Track b ob i lo hi) (u : Occ M) (profile : EndProfile t u) :
    EndProfile (F.lift t) u := fun x => profile (F.get x)

end LineMap

noncomputable def fromInjection {h : T.Hist} {b : A.Hist} {org : T.Moment → M.tree.Moment}
    {ob : A.Moment → M.tree.Moment} (f : Line b → Line h) (inj : ∀ {x y},f x=f y→x=y)
    (sur : ∀ x, ∃y,f y=x) (ord : ∀ x y,T.lt (f x).val (f y).val ↔ A.lt x.val y.val)
    (origin : ∀x,org (f x).val=ob x.val) : LineMap h b org ob := by
  let g (x : Line h) := (sur x).choose
  have eq (x : Line h) : f (g x)=x := (sur x).choose_spec
  exact ⟨g,fun y => ⟨f y,inj (eq _)⟩,fun x y => by have s := ord (g x) (g y); rw [eq x,eq y] at s; exact s,
    fun x => by have s := origin (g x); rw [eq x] at s; exact s⟩

namespace Entry
variable (e : Entry M)

noncomputable def stayMap (b : e.core.frame.Hist) (f : ∀k,e.restart.branch k≠b) :
    LineMap (stay b f) b e.orgP (fun x => x.val) := by
  let inj (x : Line b) : Line (stay (S:=e.restart) b f) := ⟨.here x.val,x.property⟩
  apply fromInjection inj
  · intro p q eq; exact Subtype.ext (Pt.here.inj (congrArg Subtype.val eq))
  · rintro ⟨p,hp⟩; cases p with
    | here x => exact ⟨⟨x,hp⟩,rfl⟩
    | next j y => exact (stay_next b f j y hp).elim
  · intro x y; exact ⟨fun xy => by cases xy with | internal t => exact t,fun t => .internal t⟩
  · intro x; rfl

noncomputable def outerMap (b : e.restart.tree.Hist) (f : ∀j,e.layer.branch j≠b) :
    LineMap (Attachment.realized (.stay (S:=e.layer) b f)) b e.Origin e.orgP := by
  let inj (x : Line b) : Line (Attachment.realized (.stay (S:=e.layer) b f)) := ⟨.old x.val,x.property⟩
  apply fromInjection inj
  · intro p q eq; exact Subtype.ext (Attachment.Point.old.inj (congrArg Subtype.val eq))
  · rintro ⟨p,hp⟩; cases p with
    | old x => exact ⟨⟨x,hp⟩,rfl⟩
    | kid j y => exact False.elim hp
  · intro x y; exact ⟨fun xy => by cases xy with | old t => exact t,fun t => .old t⟩
  · intro x; rfl

theorem entry_initial (p : Occ M) (above : Sub e.rank (node p.x)) :
    ∃u : Occ M, Initial u ∧ idx u=idx p ∧ node u.x=e.rank := by
  obtain ⟨r,rx,ri⟩ := component_at e.sat p e.w.x above
  obtain ⟨u,ur,un,init⟩ := initial_kernel e.sat r (rx ▸ e.cyclic)
  exact ⟨u,init,(idx_history ur).trans ri,un.trans (congrArg node rx)⟩

theorem full_entry_when_ends (no : ¬e.Rises) (u : Occ M) (ui : idx u=idx e.w)
    (ur : node u.x=e.rank) (q : Occ M) (qi : idx q=idx u) (rq : Sub e.rank (node q.x)) : Core u q := by
  classical
  have back : Sub (node q.x) e.rank := by
    apply Classical.byContradiction; intro n
    obtain ⟨r,wh,eq⟩ := idx_image e.sat (qi.trans ui) (show q.h=q.h from rfl)
    have rn := node_colour e.sat (type_colour eq)
    exact no ⟨r.x,wh.symm ▸ r.through,rn ▸ (show Strict e.rank (node q.x) from ⟨rq,n⟩)⟩
  have qn := (node_iff e.sat).2 ⟨(sub_iff e.sat).1 back,(sub_iff e.sat).1 rq⟩
  exact ⟨e.zero u q ui (qi.trans ui) ur qn,e.zero q u (qi.trans ui) ui qn ur⟩

noncomputable def bareStream (s : Nat → e.restart.K) (no : ¬e.Rises) :
    Σ i, Track (endlessHist s) e.orgP i (Sub e.rank) (fun _ => True) := by
  let existsU := e.entry_initial e.w (le_refl _)
  let u := existsU.choose
  have inu : Initial u := existsU.choose_spec.1
  have ui : idx u = idx e.w := existsU.choose_spec.2.1
  have ur : node u.x = e.rank := existsU.choose_spec.2.2
  let P := e.streamPulse u inu ur s
  let p := P.val
  have nonemp : Nonempty (Line (endlessHist s)) :=
    (Attachment.hist_nonempty tree_ne (endlessHist s)).elim (fun x hx => ⟨⟨x,hx⟩⟩)
  refine ⟨idx u,p.lab,p.here,fun x => (flow_rank e.sat (p.core x).2).1,
    fun x => ur ▸ (flow_rank e.sat (p.core x).1).2,
    fun x y _ => flow_trans (p.core x).2 (p.core y).1,?_,?_,?_⟩
  · intro x q flow rq
    have qi := (flow_rank e.sat (flow_trans flow (p.core x).2)).1
    exact p.past x q (e.full_entry_when_ends no u ui ur q qi rq)
  · intro x q flow _
    obtain ⟨qi,rq⟩ := (inu.all_future q).1 (flow_trans (p.core x).1 flow)
    exact P.property x q (e.full_entry_when_ends no u ui ur q qi.symm (ur ▸ rq))
  · intro q qi rq _
    obtain ⟨y,_,yh⟩ := p.past (Classical.choice nonemp) q (e.full_entry_when_ends no u ui ur q qi rq)
    exact ⟨y,yh⟩

end Entry
end Ockhamist.Construction

