import Std

/-! Self-contained maximal principle (classical choice, no mathlib dependency).
Canonical well-ordered choice segments are initial segments of one another.
Used only as a foundation for the nonprincipal ultrafilter, not as a
completeness hypothesis. -/
namespace Ockhamist.Foundation
universe u
variable {α : Type u}

abbrev Pred (α : Type u) := α → Prop
def Inc (s t : Pred α) := ∀ x, s x → t x
def Seg (lt : α → α → Prop) (C : Pred α) (x : α) := fun y => C y ∧ lt y x
def LinearOn (lt : α → α → Prop) (C : Pred α) := ∀ x y, C x → C y → x = y ∨ lt x y ∨ lt y x
def MinOn (lt : α → α → Prop) (C : Pred α) := ∀ s, Inc s C → (∃ x, s x) →
  ∃ m, s m ∧ ∀ y, s y → ¬ lt y m
def Beyond (lt : α → α → Prop) (C : Pred α) (x : α) := ∀ y, C y → lt y x

noncomputable def pick (lt : α → α → Prop) (C : Pred α) : Option α := by
  classical
  exact if h : ∃ x, Beyond lt C x then some h.choose else none

theorem pick_of_beyond {lt : α → α → Prop} {C : Pred α} (h : ∃ x, Beyond lt C x) :
    ∃ x, pick lt C = some x ∧ Beyond lt C x := by
  classical
  exact ⟨h.choose,by simp [pick,h],h.choose_spec⟩

structure Good (lt : α → α → Prop) (C : Pred α) : Prop where
  lin : LinearOn lt C
  min : MinOn lt C
  sel : ∀ x, C x → pick lt (Seg lt C x) = some x

def Align (lt : α → α → Prop) (C D : Pred α) (x : α) :=
  D x ∧ Seg lt C x = Seg lt D x

private theorem lower_align {lt : α → α → Prop} (tr : ∀ {x y z}, lt x y → lt y z → lt x z)
    {C D : Pred α} {x v : α} (ag : Align lt C D x) (cv : C v) (vx : lt v x) :
    Align lt C D v := by
  have eqv (y) : (C y ∧ lt y x) ↔ (D y ∧ lt y x) := Iff.of_eq (congrFun ag.2 y)
  refine ⟨((eqv v).1 ⟨cv,vx⟩).1,funext fun y => propext ?_⟩
  exact ⟨fun h => ⟨((eqv y).1 ⟨h.1,tr h.2 vx⟩).1,h.2⟩,
    fun h => ⟨((eqv y).2 ⟨h.1,tr h.2 vx⟩).1,h.2⟩⟩

private theorem first_gap {lt : α → α → Prop} {C D : Pred α} (gc : Good lt C)
    (gap : ¬ ∀ x, C x → Align lt C D x) :
    ∃ m, C m ∧ ¬ Align lt C D m ∧ ∀ y, C y → lt y m → Align lt C D y := by
  classical
  have ex : ∃ x, C x ∧ ¬ Align lt C D x :=
    Classical.byContradiction (fun no => gap (fun x cx => Classical.byContradiction (fun h => no ⟨x,cx,h⟩)))
  obtain ⟨m,⟨cm,mg⟩,min⟩ := gc.min (fun x => C x ∧ ¬ Align lt C D x) (fun _ h => h.1) ex
  exact ⟨m,cm,mg,fun y cy ym => Classical.byContradiction (fun h => min y ⟨cy,h⟩ ym)⟩

private theorem past_gap {lt : α → α → Prop} (tr : ∀ {x y z}, lt x y → lt y z → lt x z)
    {C D : Pred α} (gd : Good lt D) {x y : α} (dy : D y) (yg : ¬ Align lt D C y)
    (xp : ∀ v, C v → lt v x → Align lt C D v) :
    Inc (Seg lt C x) (Seg lt D y) := by
  intro v ⟨cv,vx⟩
  have av := xp v cv vx
  refine ⟨av.1,?_⟩
  rcases gd.lin v y av.1 dy with rfl | vy | yv
  · exact (yg ⟨cv,av.2.symm⟩).elim
  · exact vy
  · exact (yg (lower_align (lt:=lt) tr (C:=D) (D:=C) (x:=v) ⟨cv,av.2.symm⟩ dy yv)).elim

theorem good_compare {lt : α → α → Prop} (tr : ∀ {x y z}, lt x y → lt y z → lt x z)
    {C D : Pred α} (gc : Good lt C) (gd : Good lt D) :
    (∀ x, C x → Align lt C D x) ∨ (∀ y, D y → Align lt D C y) := by
  classical
  by_cases hc : ∀ x, C x → Align lt C D x
  · exact Or.inl hc
  refine Or.inr (Classical.byContradiction ?_)
  intro hd
  obtain ⟨x,cx,xg,xp⟩ := first_gap gc hc
  obtain ⟨y,dy,yg,yp⟩ := first_gap gd hd
  have eq : Seg lt C x = Seg lt D y := funext fun v =>
    propext ⟨past_gap (lt:=lt) tr gd dy yg xp v,past_gap (lt:=lt) tr gc cx xg yp v⟩
  have xy : x = y := Option.some.inj ((gc.sel x cx).symm.trans ((congrArg (pick lt) eq).trans (gd.sel y dy)))
  subst y; exact xg ⟨dy,eq⟩

def largeChain (lt : α → α → Prop) (x : α) := ∃ C : Pred α, Good lt C ∧ C x

private theorem back_in_chain {lt : α → α → Prop} (tr : ∀ {x y z}, lt x y → lt y z → lt x z)
    {C : Pred α} (gc : Good lt C) {m y : α} (cm : C m)
    (uy : largeChain lt y) (ym : lt y m) : C y := by
  obtain ⟨D,gd,dy⟩ := uy
  rcases good_compare (lt:=lt) tr gc gd with cd | dc
  · exact ((Iff.of_eq (congrFun (cd m cm).2 y)).2 ⟨dy,ym⟩).1
  · exact (dc y dy).1

theorem large_good {lt : α → α → Prop} (tr : ∀ {x y z}, lt x y → lt y z → lt x z) :
    Good lt (largeChain lt) := by
  constructor
  · rintro x y ⟨C,gc,cx⟩ ⟨D,gd,dy⟩
    rcases good_compare (lt:=lt) tr gc gd with cd | dc
    · exact gd.lin x y (cd x cx).1 dy
    · exact gc.lin x y cx (dc y dy).1
  · intro A inc ex
    obtain ⟨x,ax⟩ := ex
    obtain ⟨C,gc,cx⟩ := inc x ax
    obtain ⟨m,⟨am,cm⟩,nm⟩ := gc.min (fun a => A a ∧ C a) (fun _ h => h.2) ⟨x,ax,cx⟩
    exact ⟨m,am,fun y ay ym => nm y ⟨ay,back_in_chain (lt:=lt) tr gc cm (inc y ay) ym⟩ ym⟩
  · rintro x ⟨C,gc,cx⟩
    have eq : Seg lt (largeChain lt) x = Seg lt C x := funext fun y => propext
      ⟨fun h => ⟨back_in_chain (lt:=lt) tr gc cx h.1 h.2,h.2⟩,fun h => ⟨⟨C,gc,h.1⟩,h.2⟩⟩
    rw [eq]; exact gc.sel x cx

private theorem extend_good {lt : α → α → Prop} (ir : ∀ x, ¬ lt x x)
    (tr : ∀ {x y z}, lt x y → lt y z → lt x z) {C : Pred α} (gc : Good lt C)
    {top} (pt : pick lt C = some top) (ht : Beyond lt C top) :
    Good lt (fun x => C x ∨ x = top) := by
  classical
  constructor
  · intro x y hx hy
    rcases hx with cx | rfl <;> rcases hy with cy | rfl
    · exact gc.lin x y cx cy
    · exact Or.inr (Or.inl (ht x cx))
    · exact Or.inr (Or.inr (ht y cy))
    · exact Or.inl rfl
  · intro A inc ex
    by_cases hit : ∃ x, A x ∧ C x
    · obtain ⟨x,⟨ax,cx⟩,mn⟩ := gc.min (fun a => A a ∧ C a) (fun _ h => h.2) hit
      refine ⟨x,ax,fun y ay yx => ?_⟩
      rcases inc y ay with cy | rfl
      · exact mn y ⟨ay,cy⟩ yx
      · exact ir x (tr (ht x cx) yx)
    · obtain ⟨x,ax⟩ := ex
      have only (y) (ay : A y) : y = top := (inc y ay).resolve_left (fun cy => hit ⟨y,ay,cy⟩)
      exact ⟨x,ax,fun y ay => (only y ay).symm ▸ (only x ax).symm ▸ ir top⟩
  · intro x hx
    rcases hx with cx | rfl
    · have eq : Seg lt (fun y => C y ∨ y = top) x = Seg lt C x := funext fun y => propext
        ⟨fun h => ⟨h.1.elim id (fun e => (ir x (tr (ht x cx) (e ▸ h.2))).elim),h.2⟩,fun h => ⟨Or.inl h.1,h.2⟩⟩
      rw [eq]; exact gc.sel x cx
    · have eq : Seg lt (fun y => C y ∨ y = x) x = C := funext fun y => propext
        ⟨fun h => h.1.elim id (fun e => (ir x (e ▸ h.2)).elim), fun cy => ⟨Or.inl cy,ht y cy⟩⟩
      rw [eq]; exact pt

theorem maximal_principle (lt : α → α → Prop) (ir : ∀ x, ¬ lt x x)
    (tr : ∀ {x y z}, lt x y → lt y z → lt x z)
    (ub : ∀ C, LinearOn lt C → ∃ x, ∀ y, C y → y = x ∨ lt y x) :
    ∃ x, ∀ y, ¬ lt x y := by
  classical
  let U := largeChain lt
  have gu : Good lt U := large_good (lt:=lt) tr
  obtain ⟨x,upper⟩ := ub U gu.lin
  refine ⟨x,fun y xy => ?_⟩
  have beyond : Beyond lt U y := fun z hz => (upper z hz).elim (fun eq => eq ▸ xy) (fun l => tr l xy)
  obtain ⟨t,pt,ht⟩ := pick_of_beyond ⟨y,beyond⟩
  have extG := extend_good ir tr gu pt ht
  exact ir t (ht t ⟨_,extG,Or.inr rfl⟩)

end Ockhamist.Foundation

