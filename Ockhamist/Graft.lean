import Ockhamist.RootTrack

namespace Ockhamist.Construction
universe u
variable {M : Model.{u}} {S : Attachment.System.{u}} (org : S.tree.Moment → M.tree.Moment)
    (old : S.base.Moment → M.tree.Moment) (kid : (i : S.I) → (S.fiber i).Moment → M.tree.Moment)

noncomputable def graftJoin (j : S.I) (b : (S.fiber j).Hist)
    (go : ∀x,org (.old x)=old x) (gk : ∀x,org (.kid j x)=kid j x) :
    Joined (S.branch j) b (Attachment.realized (.pass (S:=S) j b)) old (kid j) org := by
  let h := Attachment.realized (.pass (S:=S) j b)
  let l (x : Line (S.branch j)) : Line h := ⟨.old x.val,x.property⟩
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
  · intro x; cases x with | inl x => exact go x.val | inr x => exact gk x.val

noncomputable def graftStayMap (b : S.base.Hist) (f : ∀j,S.branch j≠b) (orig : ∀x,org (.old x)=old x) :
    LineMap (Attachment.realized (.stay (S:=S) b f)) b org old := by
  let inj (x : Line b) : Line (Attachment.realized (.stay (S:=S) b f)) := ⟨.old x.val,x.property⟩
  apply fromInjection inj
  · intro p q eq; exact Subtype.ext (Attachment.Point.old.inj (congrArg Subtype.val eq))
  · rintro ⟨p,hp⟩; cases p with
    | old x => exact ⟨⟨x,hp⟩,rfl⟩
    | kid j y => exact False.elim hp
  · intro x y; exact ⟨fun xy => by cases xy with | old t => exact t,fun t => .old t⟩
  · intro x; exact orig x.val


def graftStayCopy (h : S.base.Hist) (f : ∀j,S.branch j≠h) (orig : ∀x,org (.old x)=old x) :
    FinalCopy h (Attachment.realized (.stay (S:=S) h f)) old org where
  put x := ⟨.old x.val,x.property⟩
  here x := orig x.val
  forward _ _ xy := .old xy
  reflects := by
    rintro x ⟨z,hz⟩ xz; cases xz with
    | old xy => exact ⟨⟨_,hz⟩,xy,rfl⟩
    | enter _ => exact False.elim hz


def graftPassCopy (j : S.I) (h : (S.fiber j).Hist) (orig : ∀x,org (.kid j x)=kid j x) :
    FinalCopy h (Attachment.realized (.pass (S:=S) j h)) (kid j) org where
  put x := ⟨.kid j x.val,⟨x.val,x.property,rfl⟩⟩
  here x := orig x.val
  forward _ _ xy := .kid xy
  reflects := by
    rintro x ⟨z,hz⟩ xz; cases xz with
    | kid xy => obtain ⟨y,hy,eq⟩ := hz; cases eq; exact ⟨⟨_,hy⟩,xy,rfl⟩


end Ockhamist.Construction

