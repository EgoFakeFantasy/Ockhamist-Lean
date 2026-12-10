import Ockhamist.GlobalTrack

namespace Ockhamist.Construction
open Canonical Temporal
universe u v
variable {M : Model.{u}} {A B T : Tree.{v}}

noncomputable def uncutGood (sat : DomainSaturated M) (p : Occ M) :
    Track p.h id (idx p) (fun _=>True) (fun _=>True) := by
  let lab (x : Line p.h) : Occ M := ⟨x.val,p.h,p.allowed,x.property⟩
  refine ⟨lab,fun _ => rfl,fun _ => idx_history rfl,fun _ => trivial,
    fun x y xy => real_flow (show (lab x).later (lab y) from ⟨rfl,xy⟩),?_,?_,?_⟩
  · intro x q qr _; obtain ⟨r,rx,eq⟩ := realize_behind sat qr
    let z : Line p.h := ⟨r.x,(show r.h=p.h from rx.1) ▸ r.through⟩
    exact ⟨z,rx.2,(eq_of_occ (show (lab z).x=r.x from rfl) rx.1.symm) ▸ eq⟩
  · intro x q rq _; obtain ⟨r,xr,eq⟩ := flow_image sat rq
    let z : Line p.h := ⟨r.x,(show r.h=p.h from xr.1.symm) ▸ r.through⟩
    exact ⟨z,xr.2,(eq_of_occ (show (lab z).x=r.x from rfl) xr.1) ▸ eq⟩
  · intro q qi _ _; obtain ⟨r,ph,eq⟩ := idx_image sat qi (show q.h=q.h from rfl)
    let z : Line p.h := ⟨r.x,ph.symm ▸ r.through⟩
    exact ⟨z,(eq_of_occ (show (lab z).x=r.x from rfl) ph) ▸ eq⟩

noncomputable def uncutBoundary (sat : DomainSaturated M) (h : M.tree.Hist) (u : Occ M)
    (ini : Initial u) (lub : HistLub h (node u.x)) :
    {tr : Track h id (idx u) (fun _=>True) (fun n=>Strict n (node u.x)) // EndProfile tr u} := by
  let path := path_of_lub sat lub
  let yes (x : Line h) := boundary_total sat u ini path x.property
  let lab (x : Line h) := (yes x).choose
  have law (x : Line h) : Boundary h u x.val (lab x) := (yes x).choose_spec
  let tr : Track h id (idx u) (fun _=>True) (fun n=>Strict n (node u.x)) := {
    lab := lab, here := fun x => (law x).here, index := fun x => (law x).idx_eq sat,
    lower := fun _=>trivial, forward := fun x y xy => bound_flow sat path (law x) (law y) y.property xy,
    past := by
      intro x q fl _
      obtain ⟨y,hy,yx,s,m,eq⟩ := bound_past sat ini path (law x) x.property q fl
      exact ⟨⟨y,hy⟩,yx,typetrans (boundary_unique sat path (law ⟨y,hy⟩) m) eq⟩
    future := by
      intro x q fl low
      obtain ⟨y,hy,xy,s,m,eq⟩ := bound_future_below sat path (law x) x.property q fl low
      exact ⟨⟨y,hy⟩,xy,typetrans (boundary_unique sat path (law ⟨y,hy⟩) m) eq⟩
    covers := by
      intro q qi _ low
      obtain ⟨y,hy,r,m,eq⟩ := mark_range sat path u q rfl qi low
      exact ⟨⟨y,hy⟩,typetrans (boundary_unique sat path (law ⟨y,hy⟩) (.below m)) eq⟩ }
  refine ⟨tr,?_⟩; intro x
  refine ⟨(law x).here ▸ lub.1 _ x.property,?_⟩
  intro eq; cases law x with
  | cap _ _ core => exact core
  | below m =>
    have xd : node x.val=node u.x := (congrArg node m.here).symm.trans eq
    exact ((mark_low path.upper m).2 (xd ▸ le_refl _)).elim

/-- Final gluing at an omitted root history: no minimal condensation
node of the original source is assumed. -/
noncomputable def Joined.finish {a : A.Hist} {b : B.Hist} {h : T.Hist}
    {oa : A.Moment → M.tree.Moment} {ob : B.Moment → M.tree.Moment} {org : T.Moment → M.tree.Moment}
    (J : Joined a b h oa ob org) (sat : DomainSaturated M) (u : Occ M) (ini : Initial u)
    (P : Track a oa (idx u) (fun _=>True) (fun n=>Strict n (node u.x))) (bound : EndProfile P u)
    (R : Track b ob (idx u) (Sub (node u.x)) (fun _=>True)) :
    Track h org (idx u) (fun _=>True) (fun _=>True) := by
  classical
  let lab (x : Line h) := Sum.elim P.lab R.lab (J.cut x)
  have L {x y} (e : J.cut x=.inl y) : lab x=P.lab y := by simp [lab,e]
  have K {x y} (e : J.cut x=.inr y) : lab x=R.lab y := by simp [lab,e]
  have divide (q : Occ M) (qi : idx q=idx u) : Strict (node q.x) (node u.x) ∨ Sub (node u.x) (node q.x) := by
    by_cases back : Sub (node u.x) (node q.x)
    · exact .inr back
    · exact .inl ⟨(rank_comparable sat qi).resolve_right back,back⟩
  have cross (x : Line a) (y : Line b) : Flow (P.lab x) (R.lab y) := by
    obtain ⟨xu,cap⟩ := bound x
    by_cases eq : node (P.lab x).x=node u.x
    · exact flow_trans (cap eq).2 ((ini.all_future _).2 ⟨(R.index y).symm,R.lower y⟩)
    · have l : Strict (node (P.lab x).x) (node u.x) := ⟨xu,fun rev => eq ((node_iff sat).2
        ⟨(sub_iff sat).1 xu,(sub_iff sat).1 rev⟩)⟩
      exact flow_strict sat ((P.index x).trans (R.index y).symm) (lt_le l (R.lower y))
  refine ⟨lab,?_,?_,fun _=>trivial,?_,?_,?_,?_⟩
  · intro x; rw [J.origin x]; cases e : J.cut x with
    | inl y => exact L e ▸ P.here y
    | inr y => exact K e ▸ R.here y
  · intro x; cases e : J.cut x with
    | inl y => exact L e ▸ P.index y
    | inr y => exact K e ▸ R.index y
  · intro x y xy; have cmp := (J.before _ _).1 xy
    cases ex : J.cut x with
    | inl v => cases ey : J.cut y with
      | inl w => exact L ex ▸ L ey ▸ P.forward v w (by simpa [seqLt,ex,ey] using cmp)
      | inr w => exact L ex ▸ K ey ▸ cross v w
    | inr v => cases ey : J.cut y with
      | inl w => exact (show False by simpa [seqLt,ex,ey] using cmp).elim
      | inr w => exact K ex ▸ K ey ▸ R.forward v w (by simpa [seqLt,ex,ey] using cmp)
  · intro x q fl _; cases ex : J.cut x with
    | inl v =>
      obtain ⟨w,wv,eq⟩ := P.past v q (L ex ▸ fl) trivial
      exact ⟨J.left w,(J.before _ _).2 (by rw [J.cut_left,ex]; exact wv),L (J.cut_left _) ▸ eq⟩
    | inr v =>
      have f : Flow q (R.lab v) := K ex ▸ fl
      have qi := (flow_rank sat f).1.trans (R.index v)
      rcases divide q qi with low|hi
      · obtain ⟨w,eq⟩ := P.covers q qi trivial low
        exact ⟨J.left w,(J.before _ _).2 (by rw [J.cut_left,ex]; trivial),L (J.cut_left _) ▸ eq⟩
      · obtain ⟨w,wv,eq⟩ := R.past v q f hi
        exact ⟨J.right w,(J.before _ _).2 (by rw [J.cut_right,ex]; exact wv),K (J.cut_right _) ▸ eq⟩
  · intro x q fl _; cases ex : J.cut x with
    | inr v =>
      obtain ⟨w,vw,eq⟩ := R.future v q (K ex ▸ fl) trivial
      exact ⟨J.right w,(J.before _ _).2 (by rw [ex,J.cut_right]; exact vw),K (J.cut_right _) ▸ eq⟩
    | inl v =>
      have f : Flow (P.lab v) q := L ex ▸ fl
      have qi := (flow_rank sat f).1.symm.trans (P.index v)
      rcases divide q qi with low|hi
      · obtain ⟨w,vw,eq⟩ := P.future v q f low
        exact ⟨J.left w,(J.before _ _).2 (by rw [ex,J.cut_left]; exact vw),L (J.cut_left _) ▸ eq⟩
      · obtain ⟨w,eq⟩ := R.covers q qi hi trivial
        exact ⟨J.right w,(J.before _ _).2 (by rw [ex,J.cut_right]; trivial),K (J.cut_right _) ▸ eq⟩
  · intro q qi _ _; rcases divide q qi with low|hi
    · obtain ⟨w,eq⟩ := P.covers q qi trivial low; exact ⟨J.left w,L (J.cut_left _) ▸ eq⟩
    · obtain ⟨w,eq⟩ := R.covers q qi hi trivial; exact ⟨J.right w,K (J.cut_right _) ▸ eq⟩

end Ockhamist.Construction

