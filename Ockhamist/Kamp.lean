import Ockhamist.Frame

namespace Ockhamist.Native.World

abbrev lt := rel .f
abbrev eqv := rel .c

theorem f_trans {x y z : World} (xy : lt x y) (yz : lt y z) : lt x z := fun a h=>
  yz a (xy _ (x.mono (.basic (.l2 a)) h))

theorem c_refl (x : World) : eqv x x := fun a h=>x.mono (.basic (.bt a)) h
theorem c_symm {x y : World} (xy : eqv x y) : eqv y x := converse .c xy
theorem c_trans {x y z : World} (xy : eqv x y) (yz : eqv y z) : eqv x z := by
  apply (rel_iff _ _ _).2; intro a za
  have ydia := (rel_iff _ _ _).1 yz _ za
  exact c_symm xy _ (y.mono (.basic (.be a)) ydia)

/-- Distinguishing formula in the indicated orientation. -/
theorem distinguish {x y : World} (ne : x≠y) : ∃a,x.mem a ∧ ¬y.mem a := by
  apply Classical.byContradiction; intro no
  apply ne; apply World.ext; intro a
  constructor
  · intro h; exact Classical.byContradiction (fun n=>no ⟨a,h,n⟩)
  · intro h; exact Classical.byContradiction (fun n=>no ⟨a.neg,(x.neg _).2 n,fun yn=>(y.neg _).1 yn h⟩)

theorem not_rel {x y : World} {d} (bad : ¬ rel d x y) : ∃a,x.mem (Fm.box d a) ∧ ¬y.mem a := by
  apply Classical.byContradiction; intro no
  exact bad (fun a h=>Classical.byContradiction (fun n => no ⟨a,h,n⟩))

/-- L4 forces weak connectedness amongst strict successors (and, by
the printed mirror L4, amongst strict predecessors). -/
theorem linear (v : Reynolds.TimeDir) {x y z : World} (xy : rel v.d x y) (xz : rel v.d x z) :
    y=z ∨ rel v.d y z ∨ rel v.d z y := by
  classical
  by_cases eq : y=z
  · exact Or.inl eq
  by_cases yz : rel v.d y z
  · exact Or.inr (Or.inl yz)
  by_cases zy : rel v.d z y
  · exact Or.inr (Or.inr zy)
  exfalso
  obtain ⟨a,ya,za⟩ := not_rel yz
  obtain ⟨b,zb,yb⟩ := not_rel zy
  obtain ⟨e,ye,ze⟩ := distinguish eq
  let A := e.and ((Fm.box v.d a).and b.neg)
  let Z := e.neg.and ((Fm.box v.d b).and a.neg)
  have yA : y.mem A := (y.pair _ _).2 ⟨ye,(y.pair _ _).2 ⟨ya,(y.neg _).2 yb⟩⟩
  have zZ : z.mem Z := (z.pair _ _).2 ⟨(z.neg _).2 ze,(z.pair _ _).2 ⟨zb,(z.neg _).2 za⟩⟩
  have yes := x.mono (show Ent _ _ from .basic (.l4 v A Z)) ((x.pair _ _).2
    ⟨(x.poss_iff _ _).2 ⟨y,xy,yA⟩,(x.poss_iff _ _).2 ⟨z,xz,zZ⟩⟩)
  rcases (x.disj _ _).1 yes with t | t
  · obtain ⟨w,_,wAZ⟩ := (x.poss_iff _ _).1 t
    obtain ⟨wA,wZ⟩ := (w.pair _ _).1 wAZ
    exact (w.neg _).1 ((w.pair _ _).1 wZ).1 ((w.pair _ _).1 wA).1
  · rcases (x.disj _ _).1 t with q|q
    · obtain ⟨w,_,ww⟩ := (x.poss_iff _ _).1 q
      obtain ⟨wA,wd⟩ := (w.pair _ _).1 ww
      obtain ⟨u,wu,uZ⟩ := (w.poss_iff _ _).1 wd
      exact (u.neg _).1 ((u.pair _ _).1 ((u.pair _ _).1 uZ).2).2
        (wu a ((w.pair _ _).1 ((w.pair _ _).1 wA).2).1)
    · obtain ⟨w,_,ww⟩ := (x.poss_iff _ _).1 q
      obtain ⟨wZ,wd⟩ := (w.pair _ _).1 ww
      obtain ⟨u,wu,uA⟩ := (w.poss_iff _ _).1 wd
      exact (u.neg _).1 ((u.pair _ _).1 ((u.pair _ _).1 uA).2).2
        (wu b ((w.pair _ _).1 ((w.pair _ _).1 wZ).2).1)

def col (x y : World) := x=y ∨ lt x y ∨ lt y x
theorem col_refl (x : World) : col x x := Or.inl rfl
theorem col_symm {x y : World} : col x y → col y x := fun h=>h.elim
  (fun h=>Or.inl h.symm) (fun h=>Or.inr h.symm)
theorem col_trans {x y z : World} (xy : col x y) (yz : col y z) : col x z := by
  rcases xy with rfl|xy|yx
  · exact yz
  · rcases yz with rfl|yz|zy
    · exact Or.inr (Or.inl xy)
    · exact Or.inr (Or.inl (f_trans xy yz))
    · rcases linear .back (converse .f xy) (converse .f zy) with eq|xz|zx
      · exact Or.inl eq
      · exact Or.inr (Or.inr (converse .p xz))
      · exact Or.inr (Or.inl (converse .p zx))
  · rcases yz with rfl|yz|zy
    · exact Or.inr (Or.inr yx)
    · exact linear .forward yx yz
    · exact Or.inr (Or.inr (f_trans zy yx))

theorem atom_agree {x y : World} (xy : eqv x y) (n : Nat) :
    x.mem (.atom n) ↔ y.mem (.atom n) :=
  ⟨fun h=>xy _ (x.mono (.basic (.anf n)) h),fun h=>c_symm xy _ (y.mono (.basic (.anf n)) h)⟩

theorem box_agree {x y : World} (xy : eqv x y) (a : Fm) :
    x.mem (Fm.box .c a) ↔ y.mem (Fm.box .c a) := by
  rw [x.box_iff,y.box_iff]
  exact ⟨fun h z yz=>h z (c_trans xy yz),fun h z xz=>h z (c_trans (c_symm xy) xz)⟩

theorem past_atom {x y : World} (xy : eqv x y) (n) (h : x.mem (Fm.poss .p (.atom n))) :
    y.mem (Fm.poss .p (.atom n)) := by
  have ph := xy _ (x.mono (.basic (.hn (.atom n))) h)
  obtain ⟨t,yt,ht⟩ := (y.poss_iff _ _).1 ph
  obtain ⟨u,tu,hu⟩ := (t.poss_iff _ _).1 ht
  exact (y.poss_iff _ _).2 ⟨t,yt,(atom_agree tu n).2 hu⟩

theorem name_agree {x y : World} (xy : eqv x y) (n) :
    x.mem (name n) ↔ y.mem (name n) := by
  have one {x y : World} (xy : eqv x y) (h : x.mem (name n)) : y.mem (name n) := by
    obtain ⟨a,p⟩ := (x.pair _ _).1 h
    apply (y.pair _ _).2; refine ⟨(atom_agree xy _).1 a,?_⟩
    exact Classical.byContradiction (fun no=>(x.neg _).1
      (past_atom (c_symm xy) n ((y.neg _).2 no)) p)
  exact ⟨one xy,one (c_symm xy)⟩

theorem name_once {x y : World} {n} (xy : col x y) (a : x.mem (name n)) (b : y.mem (name n)) : x=y := by
  have no {x y : World} (lt : lt x y) (a : x.mem (name n)) (b : y.mem (name n)) : False :=
    (x.neg _).1 (converse .f lt _ ((y.pair _ _).1 b).2) ((x.pair _ _).1 a).1
  rcases xy with e|h|h; exact e; exact (no h a b).elim; exact (no h b a).elim

theorem no_double {x y : World} (h : col x y) (xy : eqv x y) : x=y := by
  obtain ⟨n,nx⟩ := x.hasName
  exact name_once h nx ((name_agree xy _).1 nx)

theorem past_lift {x y z : World} (xy : eqv x y) (zx : lt z x) : ∃t,lt t y ∧ eqv z t := by
  obtain ⟨n,nz⟩ := z.hasName
  have move (a : Fm) (za : z.mem a) : ∃t,lt t y ∧ t.mem (name n) ∧ ∃u,eqv t u ∧ u.mem a := by
    let f := (name n).and a
    have h := (x.poss_iff .p f).2 ⟨z,converse .f zx,(z.pair _ _).2 ⟨nz,za⟩⟩
    obtain ⟨t,yt,ht⟩ := (y.poss_iff _ _).1 (xy _ (x.mono (.basic (.hn f)) h))
    obtain ⟨u,tu,pu⟩ := (t.poss_iff _ _).1 ht
    exact ⟨t,converse .p yt,(name_agree tu n).2 ((u.pair _ _).1 pu).1,u,tu,((u.pair _ _).1 pu).2⟩
  obtain ⟨t,ty,tn,_⟩ := move _ nz
  refine ⟨t,ty,?_⟩
  intro a za
  obtain ⟨t',ty',tn',u,tu,ua⟩ := move _ za
  have eq := name_once (col_trans (Or.inr (Or.inl ty')) (Or.inr (Or.inr ty))) tn' tn
  exact (c_symm (eq ▸ tu : eqv t u)) _ ua

theorem terminal_agree {x y : World} (xy : eqv x y) (terminal : ∀t,¬lt x t) : ∀t,¬lt y t := by
  have p := (x.box_iff .f Fm.bot).2 (fun t h=>(terminal t h).elim)
  intro t yt; exact t.bottom (yt _ (xy _ (x.mono (.basic .mb) p)))

end Ockhamist.Native.World
