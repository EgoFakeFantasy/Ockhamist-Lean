import Ockhamist.Intervals

namespace Ockhamist.Construction
open Canonical Temporal Cut
universe u v
variable {M : Model.{u}} {T : Tree.{v}}

/-- A point of one ACTUAL history, not a point of an independently
selected future/past history. -/
abbrev Line (h : T.Hist) := {x : T.Moment // h.val x}

/-- A labelled line fragment. Lower and upper predicates specify which
ranks the piece pays for itself; boundary points may be present even when
the open future predicate excludes their rank. -/
structure Track (h : T.Hist) (origin : T.Moment → M.tree.Moment)
    (i : TimeIndex M) (lo hi : Node M → Prop) where
  lab : Line h → Occ M
  here : ∀ x, (lab x).x = origin x.val
  index : ∀ x, idx (lab x) = i
  lower : ∀ x, lo (node (lab x).x)
  forward : ∀ x y, T.lt x.val y.val → Flow (lab x) (lab y)
  past : ∀ x q, Flow q (lab x) → lo (node q.x) →
    ∃ z, T.lt z.val x.val ∧ SameType (lab z) q
  future : ∀ x q, Flow (lab x) q → hi (node q.x) →
    ∃ z, T.lt x.val z.val ∧ SameType (lab z) q
  covers : ∀ q, idx q=i → lo (node q.x) → hi (node q.x) →
    ∃ z, SameType (lab z) q

def EndProfile {h : T.Hist} {org : T.Moment → M.tree.Moment} {i lo hi}
    (tr : Track h org i lo hi) (u : Occ M) :=
  ∀ x, Sub (node (tr.lab x).x) (node u.x) ∧
    (node (tr.lab x).x=node u.x → Core u (tr.lab x))

/-- On a lifted history precisely the ranks allowed by this predicate
belong to the actual remaining cut. -/
def CutRange (A : Anchors M.tree) (b : A.frame.Hist) (lo : Node M → Prop) :=
  ∀ x, (A.liftHist b).val x → (A.up x ↔ lo (node x))

theorem lifted_upper (sat : DomainSaturated M) (A : Anchors M.tree) (b : A.frame.Hist)
    (N : Node M) : CutUpper A b N ↔ HistUpper (A.liftHist b) N := by
  constructor
  · intro up x hx; classical
    by_cases u : A.up x
    · exact up ⟨x,u⟩ ((A.lift_at b ⟨x,u⟩).1 hx)
    · obtain ⟨y,hy⟩ := Attachment.hist_nonempty A.nonempty b
      exact le_trans (time_sub sat (A.before_all (A.touched_outside _ (A.lift_touch b) hx u) y.property)) (up y hy)
  · exact fun up x hx => up _ ((A.lift_at b x).2 hx)

theorem lifted_lub (sat : DomainSaturated M) (A : Anchors M.tree) (b : A.frame.Hist)
    (N : Node M) (l : Entry.LeafLub A b N) : HistLub (A.liftHist b) N :=
  ⟨(lifted_upper sat A b N).1 l.1,fun Q up => l.2 Q ((lifted_upper sat A b Q).2 up)⟩

theorem filtered_point {A : Anchors M.tree} {b : A.frame.Hist} {lo : Node M → Prop}
    (cut : CutRange A b lo) {x r q} (hx : (A.liftHist b).val x) (rx : r.x=x)
    (eq : SameType r q) (allowed : lo (node q.x)) (sat : DomainSaturated M) :
    ∃ z : Line b, z.val.val=x := by
  have n : node x=node q.x := (congrArg node rx).symm.trans (node_colour sat (type_colour eq))
  let p : A.point := ⟨x,(cut x hx).2 (n ▸ allowed)⟩
  exact ⟨⟨p,(A.lift_at b p).1 hx⟩,rfl⟩

/-- A designated final leaf has the full future and the whole component
above its lower cutoff. The witnesses lie on that very same designated history. -/
noncomputable def goodTrack (sat : DomainSaturated M) (A : Anchors M.tree) (b : A.frame.Hist)
    (lo : Node M → Prop) (cut : CutRange A b lo) (ok : M.allowed (A.liftHist b)) :
    Σ i, Track b (fun x => x.val) i lo (fun _ => True) := by
  let lab (x : Line b) : Occ M := ⟨x.val.val,A.liftHist b,ok,(A.lift_at b x.val).2 x.property⟩
  let x₀ : Line b := Classical.indefiniteDescription _ (Attachment.hist_nonempty A.nonempty b)
  refine ⟨idx (lab x₀),lab,fun _ => rfl,fun _ => idx_history rfl,?_,?_,?_,?_,?_⟩
  · exact fun x => (cut _ (lab x).through).1 x.val.property
  · exact fun x y lt => real_flow (show (lab x).later (lab y) from ⟨rfl,lt⟩)
  · intro x q flow allowed
    obtain ⟨r,rx,eq⟩ := realize_behind sat flow
    have hr : (A.liftHist b).val r.x := (show r.h = A.liftHist b from rx.1) ▸ r.through
    obtain ⟨z,zx⟩ := filtered_point cut hr (r:=r) rfl eq allowed sat
    exact ⟨z,show M.tree.lt z.val.val x.val.val from zx ▸ rx.2,(eq_of_occ (show (lab z).x=r.x from zx) rx.1.symm) ▸ eq⟩
  · intro x q flow _
    obtain ⟨r,xr,eq⟩ := flow_image sat flow
    have hr : (A.liftHist b).val r.x := (show r.h = A.liftHist b from xr.1.symm) ▸ r.through
    let p : A.point := ⟨r.x,A.upward x.val.property xr.2⟩
    let z : Line b := ⟨p,(A.lift_at b p).1 hr⟩
    have id : lab z = r := eq_of_occ rfl xr.1
    exact ⟨z,xr.2,id ▸ eq⟩
  · intro q qi allowed _
    obtain ⟨r,eqh,eq⟩ := idx_image sat qi (show q.h=q.h from rfl)
    have hr : (A.liftHist b).val r.x := (show r.h = A.liftHist b from eqh.symm) ▸ r.through
    obtain ⟨z,zx⟩ := filtered_point cut hr (r:=r) rfl eq allowed sat
    exact ⟨z,(eq_of_occ (show (lab z).x=r.x from zx) eqh) ▸ eq⟩

/-- Actual omitted leaf, under an arbitrary FINAL parameter incident at its
least upper bound. No fair-choice condition on the omitted history. -/
noncomputable def omittedTrack (sat : DomainSaturated M) (A : Anchors M.tree) (b : A.frame.Hist)
    (lo : Node M → Prop) (cut : CutRange A b lo) (u : Occ M) (init : Initial u)
    (l : Entry.LeafLub A b (node u.x)) :
    {t : Track b (fun x => x.val) (idx u) lo (fun n => Strict n (node u.x)) // EndProfile t u} := by
  let g := A.liftHist b
  let path := path_of_lub sat (lifted_lub sat A b _ l)
  let yes (x : Line b) := boundary_total sat u init path ((A.lift_at b x.val).2 x.property)
  let lab (x : Line b) := (yes x).choose
  have law (x : Line b) : Boundary g u x.val.val (lab x) := (yes x).choose_spec
  let tr : Track b (fun x => x.val) (idx u) lo (fun n => Strict n (node u.x)) := {
    lab := lab
    here := fun x => (law x).here
    index := fun x => (law x).idx_eq sat
    lower := fun x => (law x).here ▸ (cut _ ((A.lift_at b x.val).2 x.property)).1 x.val.property
    forward := fun x y xy => bound_flow sat path (law x) (law y) ((A.lift_at b y.val).2 y.property) xy
    past := by
      intro x q flow allowed
      obtain ⟨y,hy,yx,r,bound,eq⟩ := bound_past sat init path (law x) ((A.lift_at b x.val).2 x.property) q flow
      obtain ⟨z,zy⟩ := filtered_point cut hy bound.here eq allowed sat
      exact ⟨z,show M.tree.lt z.val.val x.val.val from zy ▸ yx,typetrans (boundary_unique sat path (law z) (zy ▸ bound)) eq⟩
    future := by
      intro x q flow low
      obtain ⟨y,hy,xy,r,bound,eq⟩ := bound_future_below sat path (law x) ((A.lift_at b x.val).2 x.property) q flow low
      let p : A.point := ⟨y,A.upward x.val.property xy⟩; let z : Line b := ⟨p,(A.lift_at b p).1 hy⟩
      exact ⟨z,xy,typetrans (boundary_unique sat path (law z) bound) eq⟩
    covers := by
      intro q qi allowed low
      obtain ⟨y,hy,r,m,eq⟩ := mark_range sat path u q rfl qi low
      obtain ⟨z,zy⟩ := filtered_point cut hy m.here eq allowed sat
      exact ⟨z,typetrans (boundary_unique sat path (law z) (.below (zy ▸ m))) eq⟩ }
  refine ⟨tr,?_⟩
  intro x
  have xn : node (lab x).x=node x.val.val := congrArg node (law x).here
  refine ⟨xn ▸ l.1 x.val x.property,?_⟩
  intro eq
  cases law x with
  | below m => exact ((mark_low path.upper m).2 ((xn.symm.trans eq) ▸ le_refl _)).elim
  | cap _ _ core => exact core

end Ockhamist.Construction

