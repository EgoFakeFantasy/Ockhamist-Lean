import Ockhamist.R103

namespace Ockhamist.Attachment
universe u

/-- Attach an arbitrary nonempty tree above each selected whole base history.
Branches are EXTENSIONAL genuine maximal chains; attachments may themselves
have arbitrary, not prelisted, actual maximal histories. -/
structure System where
  base : Tree.{u}
  I : Type u
  branch : I → base.Hist
  fiber : I → Tree.{u}
  touched : ∀ i, ∃ x, (branch i).val x
  inhabited : ∀ i, Nonempty (fiber i).Moment

inductive Point (S : System) : Type u where
  | old : S.base.Moment → Point S
  | kid : (i : S.I) → (S.fiber i).Moment → Point S

inductive Edge (S : System) : Point S → Point S → Prop where
  | old {x y} : S.base.lt x y → Edge S (.old x) (.old y)
  | enter {x i y} : (S.branch i).val x → Edge S (.old x) (.kid i y)
  | kid {i x y} : (S.fiber i).lt x y → Edge S (.kid i x) (.kid i y)

variable {S : System}

theorem irr (a : Point S) : ¬ Edge S a a := by
  intro e
  cases a with
  | old x => cases e with | old h => exact S.base.irrefl _ h
  | kid i x => cases e with | kid h => exact (S.fiber i).irrefl _ h

theorem trans {a b c : Point S} (ab : Edge S a b) (bc : Edge S b c) : Edge S a c := by
  cases ab with
  | old h => cases bc with
    | old k => exact .old (S.base.trans h k)
    | enter k => exact .enter (ancestor_mem _ h k)
  | enter h => cases bc with | kid _ => exact .enter h
  | kid h => cases bc with | kid k => exact .kid ((S.fiber _).trans h k)

def Cmp (a b : Point S) := a = b ∨ Edge S a b ∨ Edge S b a

theorem old_cmp {x y : S.base.Moment} :
    Cmp (.old x) (.old y) ↔ (x=y ∨ S.base.lt x y ∨ S.base.lt y x) := by
  constructor
  · rintro (e|a|b)
    · cases e; exact .inl rfl
    · cases a with | old h => exact .inr (.inl h)
    · cases b with | old h => exact .inr (.inr h)
  · rintro (rfl|a|b)
    · exact .inl rfl
    · exact .inr (.inl (.old a))
    · exact .inr (.inr (.old b))

theorem kid_cmp {i : S.I} {x y : (S.fiber i).Moment} :
    Cmp (.kid i x) (.kid i y) ↔ (x=y ∨ (S.fiber i).lt x y ∨ (S.fiber i).lt y x) := by
  constructor
  · rintro (e|a|b)
    · cases e; exact .inl rfl
    · cases a with | kid h => exact .inr (.inl h)
    · cases b with | kid h => exact .inr (.inr h)
  · rintro (rfl|a|b)
    · exact .inl rfl
    · exact .inr (.inl (.kid a))
    · exact .inr (.inr (.kid b))

theorem cmp_swap {x y : Point S} : Cmp x y → Cmp y x := by
  rintro (rfl|h|h)
  · exact .inl rfl
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem same_key {i j : S.I} {x : (S.fiber i).Moment} {y : (S.fiber j).Moment} :
    Cmp (.kid i x) (.kid j y) → i = j := by
  rintro (e|h|h)
  · cases e; rfl
  · cases h; rfl
  · cases h; rfl

theorem before_kid {i : S.I} {x : S.base.Moment} {y : (S.fiber i).Moment} :
    Cmp (.old x) (.kid i y) ↔ (S.branch i).val x := by
  constructor
  · rintro (e|h|h)
    · cases e
    · cases h with | enter h => exact h
    · cases h
  · exact fun h => .inr (.inl (.enter h))

theorem past_lin {a b c : Point S} (ab : Edge S a c) (bc : Edge S b c) : Cmp a b := by
  cases ab with
  | old h => cases bc with | old k => exact old_cmp.2 (S.base.pastLinear h k)
  | enter h => cases bc with
    | enter k => exact old_cmp.2 ((S.branch _).property.1 h k)
    | kid _ => exact before_kid.2 h
  | kid h => cases bc with
    | enter k => exact cmp_swap (before_kid.2 k)
    | kid k => exact kid_cmp.2 ((S.fiber _).pastLinear h k)

def Weak (a b : Point S) := a=b ∨ Edge S a b

theorem weak_trans {a b c : Point S} (ab : Weak a b) (bc : Weak b c) : Weak a c := by
  rcases ab with rfl|h; exact bc
  rcases bc with rfl|k; exact Or.inr h; exact Or.inr (trans h k)

theorem rootBelow (x : Point S) : ∃ t, Weak (.old t) x := by
  cases x with
  | old x => exact ⟨x,Or.inl rfl⟩
  | kid i y => obtain ⟨t,ht⟩ := S.touched i; exact ⟨t,Or.inr (.enter ht)⟩

def System.tree (S : System) : Tree where
  Moment := Point S
  lt := Edge S
  irrefl := irr
  trans := trans
  commonPast a b := by
    obtain ⟨u,hu⟩ := rootBelow a
    obtain ⟨v,hv⟩ := rootBelow b
    obtain ⟨r,ru,rv⟩ := S.base.commonPast u v
    have lift {x y : S.base.Moment} (e : x=y ∨ S.base.lt x y) : Weak (.old x) (.old y) :=
      e.elim (fun q => .inl (congrArg Point.old q)) (fun q => .inr (.old q))
    exact ⟨.old r,weak_trans (lift ru) hu,weak_trans (lift rv) hv⟩
  pastLinear := past_lin

end Ockhamist.Attachment

