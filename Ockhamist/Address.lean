import Ockhamist.Jumps

namespace Ockhamist.Address
open Foundation
universe u

/-- A tagged exit event has the strict order of its source condensation node;
legal says whether a given event may be spliced after the exact prior address.
Use predicates on a SET of events, not a class-indexed ordinal recursion. -/
structure Rules where
  E : Type u
  lt : E → E → Prop
  ir : ∀ x, ¬ lt x x
  tr : ∀ {x y z}, lt x y → lt y z → lt x z
  legal : (E → Prop) → E → Prop

structure Good (R : Rules) (C : R.E → Prop) : Prop where
  lin : LinearOn R.lt C
  min : MinOn R.lt C
  ok : ∀ x, C x → R.legal (Seg R.lt C x) x

abbrev Addr (R : Rules) := {C : R.E → Prop // Good R C}
variable {R : Rules}

structure Prefix (C D : Addr R) : Prop where
  sub : Inc C.val D.val
  init : ∀ {x y}, C.val x → D.val y → R.lt y x → C.val y

theorem Prefix.refl (C : Addr R) : Prefix C C := ⟨fun _ h => h,fun _ h _ => h⟩
theorem Prefix.trans {C D F : Addr R} (h : Prefix C D) (k : Prefix D F) : Prefix C F :=
  ⟨fun x hx => k.sub x (h.sub x hx),fun hx fy yx => h.init hx (k.init (h.sub _ hx) fy yx) yx⟩
theorem Prefix.antisymm {C D : Addr R} (h : Prefix C D) (k : Prefix D C) : C=D :=
  Subtype.ext (funext (fun x => propext ⟨h.sub x,k.sub x⟩))

def root (R : Rules) : Addr R := ⟨fun _ => False,⟨fun _ _ h _ => h.elim,
  fun _ sub ⟨x,hx⟩ => (sub x hx).elim,fun _ h => h.elim⟩⟩
theorem root_prefix (D : Addr R) : Prefix (root R) D := ⟨fun _ h => h.elim,fun h _ _ => h.elim⟩

def cut (D : Addr R) (e : R.E) : Addr R := ⟨Seg R.lt D.val e,⟨
  fun x y a b => D.property.lin x y a.1 b.1,
  fun _ sub ex => D.property.min _ (fun x h => (sub x h).1) ex,
  fun x hx => by
    have eq : Seg R.lt (Seg R.lt D.val e) x = Seg R.lt D.val x :=
      funext fun y => propext ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,R.tr h.2 hx.2⟩,h.2⟩⟩
    rw [eq]; exact D.property.ok x hx.1⟩⟩

theorem cut_prefix (D : Addr R) (e : R.E) : Prefix (cut D e) D :=
  ⟨fun _ h => h.1,fun hx hy l => ⟨hy,R.tr l hx.2⟩⟩

theorem cut_prefix_eq {C D : Addr R} (h : Prefix C D) {e} (ce : C.val e) : cut C e = cut D e :=
  Subtype.ext (funext (fun t => propext ⟨fun x => ⟨h.sub _ x.1,x.2⟩,fun x => ⟨h.init ce x.1 x.2,x.2⟩⟩))

structure Next (C D : Addr R) (e : R.E) : Prop where
  mem : D.val e
  cut_eq : cut D e = C

theorem Next.not_mem {C D : Addr R} {e} (n : Next C D e) : ¬ C.val e := by
  intro bad
  have g : (cut D e).val e := n.cut_eq ▸ bad
  exact R.ir e g.2

theorem first_new {C D : Addr R} (p : Prefix C D) (ne : C≠D) : ∃ e, Next C D e := by
  classical
  have diff : ∃ e, D.val e ∧ ¬ C.val e := Classical.byContradiction (fun no => ne
    (Subtype.ext (funext (fun x => propext ⟨p.sub x,fun hx => Classical.byContradiction
      (fun bad => no ⟨x,hx,bad⟩)⟩))))
  obtain ⟨e,⟨de,nc⟩,min⟩ := D.property.min (fun x => D.val x ∧ ¬ C.val x) (fun _ a => a.1) diff
  refine ⟨e,de,Subtype.ext (funext (fun x => propext ⟨?_,?_⟩))⟩
  · intro ⟨dx,xe⟩; exact Classical.byContradiction (fun no => min x ⟨dx,no⟩ xe)
  · intro cx
    have dx := p.sub x cx
    rcases D.property.lin x e dx de with rfl | l | r
    · exact (nc cx).elim
    · exact ⟨dx,l⟩
    · exact (nc (p.init cx de r)).elim

theorem Next.unique {C D : Addr R} {e f : R.E} (a : Next C D e) (b : Next C D f) : e=f := by
  rcases D.property.lin e f a.mem b.mem with eq | ef | fe
  · exact eq
  · exact (a.not_mem (b.cut_eq ▸ (show (cut D f).val e from ⟨a.mem,ef⟩))).elim
  · exact (b.not_mem (a.cut_eq ▸ (show (cut D e).val f from ⟨b.mem,fe⟩))).elim

theorem Next.lift {C D F : Addr R} {e} (n : Next C D e) (df : Prefix D F) : Next C F e :=
  ⟨df.sub _ n.mem,(cut_prefix_eq df n.mem).symm.trans n.cut_eq⟩

def RawUnion (V : Addr R → Prop) (x : R.E) := ∃ a, V a ∧ a.val x

/-- No cofinality bound/last stage is assumed: *every* chain of compatible
well-ordered addresses has a valid union. Witnesses are preserved at proper
limit lengths; this would fail for a finite-address-only construction. -/
theorem union_good (V : Addr R → Prop)
    (chain : ∀ a b, V a → V b → Prefix a b ∨ Prefix b a) : Good R (RawUnion V) := by
  have down {a : Addr R} (va : V a) {x y} (ax : a.val x) (uy : RawUnion V y) (yx : R.lt y x) : a.val y := by
    obtain ⟨b,vb,by'⟩ := uy
    rcases chain a b va vb with ab | ba
    · exact ab.init ax by' yx
    · exact ba.sub y by'
  constructor
  · rintro x y ⟨a,va,ax⟩ ⟨b,vb,by'⟩
    rcases chain a b va vb with ab | ba
    · exact b.property.lin x y (ab.sub x ax) by'
    · exact a.property.lin x y ax (ba.sub y by')
  · intro B sub ex
    obtain ⟨x,bx⟩ := ex; obtain ⟨a,va,ax⟩ := sub x bx
    obtain ⟨m,⟨bm,am⟩,min⟩ := a.property.min (fun y => B y ∧ a.val y) (fun _ h => h.2) ⟨x,bx,ax⟩
    exact ⟨m,bm,fun y by' ym => min y ⟨by',down va am (sub y by') ym⟩ ym⟩
  · rintro x ⟨a,va,ax⟩
    have eq : Seg R.lt (RawUnion V) x = Seg R.lt a.val x := funext fun y => propext
      ⟨fun h => ⟨down va ax h.1 h.2,h.2⟩,fun h => ⟨⟨a,va,h.1⟩,h.2⟩⟩
    rw [eq]; exact a.property.ok x ax

def union (V : Addr R → Prop) (chain : ∀ a b, V a → V b → Prefix a b ∨ Prefix b a) : Addr R :=
  ⟨RawUnion V,union_good V chain⟩

theorem prefix_union {V : Addr R → Prop} (chain : ∀ a b, V a → V b → Prefix a b ∨ Prefix b a)
    {a} (va : V a) : Prefix a (union V chain) := by
  refine ⟨fun x hx => ⟨a,va,hx⟩,?_⟩
  rintro x y ax ⟨b,vb,by'⟩ yx
  rcases chain a b va vb with ab | ba
  · exact ab.init ax by' yx
  · exact ba.sub y by'

end Ockhamist.Address

