import Ockhamist.Worlds

namespace Ockhamist.Native

theorem dia_split (d : Domain) (a b : Fm) :
    Ent (Fm.poss d a) ((Fm.poss d (a.and b)).disj (Fm.poss d (a.and b.neg))) := by
  have k : Ent ((Fm.box d (a.and b).neg).and (Fm.box d (a.and b.neg).neg)) (Fm.box d a.neg) :=
    ent_trans (box_conj d _ _) (box_mono d (ent_bool (by intro v; simp; grind)))
  exact lift1 k (by intro v; simp [Fm.poss]; grind)

def Req.guard (b : Fm) : Req → Req
  | .stop a => .stop (b.and a)
  | .step c d r => .step (b.and c) d r

theorem Req.guard_in (b) (r : Req) : Ent (b.and r.form) (r.guard b).form := by
  cases r <;> exact ent_bool (by intro v; simp [guard,form] <;> grind)

theorem Req.guard_out (b) (r : Req) (n) : Ent ((r.guard b).tagged n) (b.and (r.tagged n)) := by
  cases r <;> exact ent_bool (by intro v; simp [guard,tagged] <;> grind)

namespace World

theorem disj (x : World) (a b) : x.mem (a.disj b) ↔ x.mem a ∨ x.mem b := by
  simp [Fm.disj,x.neg,x.pair]; grind

theorem bottom (x : World) : ¬x.mem Fm.bot := by
  change ¬x.mem ((Fm.atom 0).and (Fm.atom 0).neg)
  rw [x.pair,x.neg]; simp

def rel (d : Domain) (x y : World) : Prop := ∀a,x.mem (Fm.box d a) → y.mem a

theorem rel_iff (d : Domain) (x y : World) :
    rel d x y ↔ ∀a,y.mem a → x.mem (Fm.poss d a) := by
  constructor
  · intro r a ha
    apply (x.neg _).2; intro bx
    exact (y.neg _).1 (r _ bx) ha
  · intro r a h
    apply Classical.byContradiction; intro no
    have p := r a.neg ((y.neg _).2 no)
    exact (x.neg _).1 p (x.mono (box_mono d into_double) h)

def modalPermit (x : World) (d : Domain) : Permit where
  yes := fun a=>x.mem (Fm.poss d a)
  down := fun h ab=>x.mono (dia_mono d ab) h
  safe := fun h bad=>(x.neg _).1 h (x.prov (.gen d bad))
  split := by
    intro a h b
    exact (x.disj _ _).1 (x.mono (dia_split d a b) h)
  tag := by
    intro a r h
    let t := Req.step Fm.bot.neg d (r.guard a)
    have ht : x.mem t.form :=
      (x.pair _ _).2 ⟨(x.neg _).2 x.bottom,x.mono (dia_mono d (r.guard_in a)) h⟩
    obtain ⟨n,hn⟩ := x.named t ht
    exact ⟨n,x.mono (dia_mono d (r.guard_out a n)) ((x.pair _ _).1 hn).2⟩

/-- Modal existence lemma inside the named strict canonical subframe.
No modal saturation of arbitrary consistent infinite types is assumed. -/
theorem poss_iff (x : World) (d : Domain) (a : Fm) :
    x.mem (Fm.poss d a) ↔ ∃y, rel d x y ∧ y.mem a := by
  constructor
  · intro h
    obtain ⟨y,ha,hy⟩ := (x.modalPermit d).produce h
    exact ⟨y,(rel_iff _ _ _).2 (fun _ hh=>hy hh),ha⟩
  · rintro ⟨y,xy,hy⟩
    exact (rel_iff _ _ _).1 xy a hy

theorem box_iff (x : World) (d : Domain) (a : Fm) :
    x.mem (Fm.box d a) ↔ ∀y,rel d x y → y.mem a := by
  refine ⟨fun h y xy=>xy a h,?_⟩
  intro h; apply Classical.byContradiction; intro no
  have no' : ¬x.mem (Fm.box d a.neg.neg) := fun bad=>no (x.mono (box_mono d double_neg) bad)
  obtain ⟨y,xy,ny⟩ := (x.poss_iff d a.neg).1 ((x.neg _).2 no')
  exact (y.neg _).1 ny (h y xy)

theorem converse {x y : World} (d : Domain) (xy : rel d x y) : rel (rev d) y x := by
  apply (rel_iff _ _ _).2
  intro a ha; exact xy _ (x.mono (unit d a) ha)

theorem hasName (x : World) : ∃n,x.mem (name n) := by
  obtain ⟨n,hn⟩ := x.named (.stop Fm.bot.neg) ((x.neg _).2 x.bottom)
  exact ⟨n,((x.pair _ _).1 hn).2⟩

theorem strict (x : World) : ¬rel .f x x := by
  obtain ⟨i,hi⟩ := x.hasName
  obtain ⟨p,hp⟩ := (x.pair _ _).1 hi
  intro loop; exact (x.neg _).1 (converse .f loop _ hp) p

end World
end Ockhamist.Native
