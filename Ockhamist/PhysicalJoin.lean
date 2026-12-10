import Ockhamist.Splice

namespace Ockhamist.Construction
open Canonical Temporal Cut Restart
universe u v
variable {M : Model.{u}} {A B T : Tree.{v}}

/-- Build the classifier from actual ordered injections whose images
exhaust a SINGLE history. No ambient unrelated history enters the line. -/
noncomputable def physicalJoin {a : A.Hist} {b : B.Hist} {h : T.Hist}
    {oa : A.Moment → M.tree.Moment} {ob : B.Moment → M.tree.Moment} {org : T.Moment → M.tree.Moment}
    (ins : Sum (Line a) (Line b) → Line h)
    (inj : ∀ {x y}, ins x=ins y → x=y)
    (surj : ∀ x, ∃ y, ins y=x)
    (ord : ∀ x y, T.lt (ins x).val (ins y).val ↔ seqLt x y)
    (phys : ∀ x, org (ins x).val=Sum.elim (fun y : Line a => oa y.val) (fun y : Line b => ob y.val) x) :
    Joined a b h oa ob org := by
  let cut (x : Line h) := (surj x).choose
  have eq (x : Line h) : ins (cut x)=x := (surj x).choose_spec
  exact ⟨cut,fun t => ⟨ins t,inj (eq _)⟩,fun x y => by have z := ord (cut x) (cut y); rw [eq x,eq y] at z; exact z,
    fun x => by have z := phys (cut x); rw [eq x] at z; exact z⟩

namespace Entry
variable (e : Entry M)

noncomputable def restartJoin (k : e.restart.K) (b : e.restart.tree.Hist) :
    Joined k.val b (pass k b) (fun x => x.val) e.orgP e.orgP := by
  let l (x : Line k.val) : Line (pass k b) := ⟨.here x.val,x.property⟩
  let r (y : Line b) : Line (pass k b) := ⟨.next k y.val,(pass_next _ _ _ _).2 ⟨rfl,y.property⟩⟩
  apply physicalJoin (Sum.elim l r)
  · intro x y eq; have h := congrArg Subtype.val eq
    cases x <;> cases y <;> change _ at h
    case inl.inl a b =>
      exact congrArg Sum.inl (Subtype.ext (Pt.here.inj h))
    case inr.inr a b =>
      exact congrArg Sum.inr (Subtype.ext (Pt.next.inj h).2)
    case inl.inr => cases h
    case inr.inl => cases h
  · rintro ⟨p,hp⟩; cases p with
    | here x => exact ⟨.inl ⟨x,hp⟩,rfl⟩
    | next j y => obtain ⟨rfl,hy⟩ := (pass_next _ _ _ _).1 hp; exact ⟨.inr ⟨y,hy⟩,rfl⟩
  · intro x y; cases x with
    | inl x => cases y with
      | inl y => exact ⟨fun h => by cases h with | internal t => exact t, fun t => .internal t⟩
      | inr y => exact ⟨fun _ => trivial,fun _ => .enter x.property⟩
    | inr x => cases y with
      | inl y => exact ⟨(fun h => by cases h),fun f => False.elim f⟩
      | inr y => exact ⟨fun h => by cases h with | deeper _ t => exact t, fun t => .deeper k t⟩
  · intro x; cases x <;> rfl

noncomputable def strictJoin (j : e.layer.I) (b : (e.after j).frame.Hist) :
    Joined j.val b (Attachment.realized (.pass (S:=e.layer) j b)) e.orgP (fun x => x.val) e.Origin := by
  let h := Attachment.realized (.pass (S:=e.layer) j b)
  let l (x : Line j.val) : Line h := ⟨.old x.val,x.property⟩
  let r (y : Line b) : Line h := ⟨.kid j y.val,⟨y.val,y.property,rfl⟩⟩
  apply physicalJoin (Sum.elim l r)
  · intro x y eq; have g := congrArg Subtype.val eq
    cases x <;> cases y
    case inl.inl a b => exact congrArg Sum.inl (Subtype.ext (Attachment.Point.old.inj g))
    case inr.inr a b =>
      have same : a.val=b.val := by injection g
      exact congrArg Sum.inr (Subtype.ext same)
    case inl.inr => cases g
    case inr.inl => cases g
  · rintro ⟨p,hp⟩; cases p with
    | old x => exact ⟨.inl ⟨x,hp⟩,rfl⟩
    | kid i y => obtain ⟨z,hz,q⟩ := hp; cases q; exact ⟨.inr ⟨_,hz⟩,rfl⟩
  · intro x y; cases x with
    | inl x => cases y with
      | inl y => exact ⟨fun h => by cases h with | old t => exact t, fun t => .old t⟩
      | inr y => exact ⟨fun _ => trivial,fun _ => .enter x.property⟩
    | inr x => cases y with
      | inl y => exact ⟨(fun h => by cases h),fun f => False.elim f⟩
      | inr y => exact ⟨fun h => by cases h with | kid t => exact t, fun t => .kid t⟩
  · intro x; cases x <;> rfl

end Entry
end Ockhamist.Construction

