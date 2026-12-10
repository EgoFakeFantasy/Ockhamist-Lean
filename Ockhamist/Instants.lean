import Ockhamist.Kamp

namespace Ockhamist.Native.Kamp
open World

instance momentSetoid : Setoid World := ⟨eqv,⟨c_refl,@c_symm,@c_trans⟩⟩
abbrev Instant := Quotient momentSetoid
def time (x : World) : Instant := Quotient.mk _ x
theorem same {x y : World} : time x=time y ↔ eqv x y :=
  ⟨fun h=>Quotient.exact h,fun h=>@Quotient.sound _ momentSetoid x y h⟩
def before (s t : Instant) := ∃x y,time x=s ∧ time y=t ∧ lt x y
def line (v : World) (t : Instant) := ∃x,col v x ∧ time x=t

theorem at_self (x : World) : line x (time x) := ⟨x,col_refl x,rfl⟩
theorem same_line {x y : World} (xy : col x y) (t : Instant) : line x t ↔ line y t :=
  ⟨fun ⟨z,xz,e⟩=>⟨z,col_trans (col_symm xy) xz,e⟩,fun ⟨z,yz,e⟩=>⟨z,col_trans xy yz,e⟩⟩
theorem earlier {x y : World} (xy : lt x y) : before (time x) (time y) := ⟨x,y,rfl,rfl,xy⟩
theorem lift {t : Instant} {y : World} (h : before t (time y)) : ∃x,time x=t ∧ lt x y := by
  obtain ⟨a,b,e,f,ab⟩ := h
  obtain ⟨x,xy,ax⟩ := past_lift (same.1 f) ab
  exact ⟨x,(same.2 (c_symm ax)).trans e,xy⟩
theorem ir (t : Instant) : ¬before t t := by
  rintro ⟨x,y,e,f,xy⟩
  have bad := no_double (.inr (.inl xy)) (same.1 (e.trans f.symm))
  exact x.strict (bad ▸ xy)
theorem trans {t u v : Instant} (tu : before t u) (uv : before u v) : before t v := by
  obtain ⟨x,y,ex,ey,xy⟩ := uv
  obtain ⟨z,ez,zx⟩ := lift (ex ▸ tu)
  exact ⟨z,y,ez,ey,f_trans zx xy⟩
theorem reflect {x y : World} (within : col x y) (h : before (time x) (time y)) : lt x y := by
  rcases within with e|a|a
  · exact (ir _ (e ▸ h)).elim
  · exact a
  · exact (ir _ (trans h (earlier a))).elim

theorem down {x : World} {s t : Instant} (xt : line x t) (st : before s t) : line x s := by
  obtain ⟨y,xy,rfl⟩ := xt; obtain ⟨z,e,zy⟩ := lift st
  exact ⟨z,col_trans xy (.inr (.inr zy)),e⟩
theorem total {x : World} {s t : Instant} (xs : line x s) (xt : line x t) :
    s=t ∨ before s t ∨ before t s := by
  obtain ⟨y,xy,rfl⟩ := xs; obtain ⟨z,xz,rfl⟩ := xt
  rcases col_trans (col_symm xy) xz with rfl|yz|zy
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (earlier yz))
  · exact Or.inr (Or.inr (earlier zy))
theorem past_linear {s t u : Instant} (su : before s u) (tu : before t u) :
    s=t ∨ before s t ∨ before t s := by
  obtain ⟨z,x,ez,ex,zx⟩ := su
  have a : line x u := ex ▸ at_self x
  exact total ⟨z,Or.inr (Or.inr zx),ez⟩ (down a tu)

def term (x : World) := ∀z,¬ lt x z

theorem terminal_roster {x y : World} (xy : eqv x y) (tx : term x) :
    ∀t,line x t ↔ line y t := by
  have one {x y : World} (xy : eqv x y) (tx : term x) : ∀{t},line x t → line y t := by
    rintro _ ⟨z,c,rfl⟩
    rcases c with rfl|xz|zx
    · exact ⟨y,col_refl _,same.2 (c_symm xy)⟩
    · exact (tx _ xz).elim
    · exact down (at_self y) (same.2 xy ▸ earlier zx)
  exact fun _=>⟨one xy tx,one (c_symm xy) (terminal_agree xy tx)⟩

theorem transport {x y : World} (xy : time x=time y) (rs : ∀t,line x t ↔ line y t)
    (v : Reynolds.TimeDir) {z} (xz : rel v.d x z) :
    ∃u, rel v.d y u ∧ time z=time u ∧ ∀t,line z t ↔ line u t := by
  have within : col x z := by cases v; exact .inr (.inl xz); exact .inr (.inr (converse .p xz))
  obtain ⟨u,yu,uz⟩ := (rs _).1 ⟨z,within,rfl⟩
  refine ⟨u,?_,uz.symm,fun t=>((same_line within t).symm.trans (rs t)).trans (same_line yu t)⟩
  cases v with
  | forward =>
    exact reflect yu (by rw [←xy,uz]; exact earlier xz)
  | back =>
    apply converse .f
    exact reflect (col_symm yu) (by rw [←xy,uz]; exact earlier (converse .p xz))

/-- If two canonical columns have the same projected instants, then
corresponding canonical types coincide. □ only uses the moment; temporal
boxes see the full ordered column in both directions. -/
theorem roster_type (a : Fm) {x y : World} (xy : time x=time y) (rs : ∀t,line x t ↔ line y t) :
    x.mem a ↔ y.mem a := by
  induction a generalizing x y with
  | atom n => exact atom_agree (same.1 xy) n
  | neg a ih => rw [x.neg,y.neg]; exact not_congr (ih xy rs)
  | and a b ia ib => rw [x.pair,y.pair]; exact and_congr (ia xy rs) (ib xy rs)
  | box d a ih =>
    have mirror (v : Reynolds.TimeDir) {x y : World} (h : time x=time y)
        (rs : ∀t,line x t ↔ line y t) (bx : x.mem (Fm.box v.d a)) : y.mem (Fm.box v.d a) := by
      apply (y.box_iff _ _).2
      intro z yz; obtain ⟨w,xw,eq,s⟩ := transport h.symm (fun t=>(rs t).symm) v yz
      exact (ih eq s).2 (xw _ bx)
    cases d with
    | c => exact box_agree (same.1 xy) a
    | f => exact ⟨mirror .forward xy rs,mirror .forward xy.symm (fun t=>(rs t).symm)⟩
    | p => exact ⟨mirror .back xy rs,mirror .back xy.symm (fun t=>(rs t).symm)⟩

theorem terminal_eq {x y : World} (xy : eqv x y) (tx : term x) : x=y := by
  apply World.ext; intro a; exact roster_type a (same.2 xy) (terminal_roster xy tx)

end Ockhamist.Native.Kamp
