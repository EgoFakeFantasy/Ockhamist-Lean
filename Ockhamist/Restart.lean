import Ockhamist.Boundary

namespace Ockhamist.Restart
universe u

/-- The entire finite-word restart tree, obtained by gluing fresh copies
after every pure exit of each preceding copy. No implicit limit point is
inserted after an infinite restart (that would alter modal C and strict P/F). -/
structure Spec where
  T : Tree.{u}
  K : Type u
  branch : K → T.Hist
  nonempty : Nonempty T.Moment

inductive Pt (S : Spec) : Type u where
  | here : S.T.Moment → Pt S
  | next : S.K → Pt S → Pt S

inductive Lt (S : Spec) : Pt S → Pt S → Prop where
  | internal {x y} : S.T.lt x y → Lt S (.here x) (.here y)
  | enter {x k z} : (S.branch k).val x → Lt S (.here x) (.next k z)
  | deeper (k) {x y} : Lt S x y → Lt S (.next k x) (.next k y)

variable {S : Spec}

def Cmp (x y : Pt S) := x=y ∨ Lt S x y ∨ Lt S y x

theorem irr (x : Pt S) : ¬Lt S x x := by
  induction x with
  | here x => intro e; cases e with | internal h => exact S.T.irrefl _ h
  | next k p ih => intro e; cases e with | deeper _ e => exact ih e

theorem trans {x y z : Pt S} (a : Lt S x y) (b : Lt S y z) : Lt S x z := by
  induction a generalizing z with
  | internal a => cases b with
    | internal b => exact .internal (S.T.trans a b)
    | enter b => exact .enter (ancestor_mem _ a b)
  | enter a => cases b with | deeper _ _ => exact .enter a
  | deeper k a ih => cases b with | deeper _ b => exact .deeper k (ih b)

theorem swap {x y : Pt S} : Cmp x y → Cmp y x := by
  rintro (rfl|l|r)
  · exact .inl rfl
  · exact .inr (.inr l)
  · exact .inr (.inl r)

theorem deep_cmp (k : S.K) {x y : Pt S} (c : Cmp x y) : Cmp (.next k x) (.next k y) := by
  rcases c with rfl|l|r
  · exact .inl rfl
  · exact .inr (.inl (.deeper k l))
  · exact .inr (.inr (.deeper k r))

theorem base_cmp {x y : S.T.Moment} (c : x=y ∨ S.T.lt x y ∨ S.T.lt y x) : Cmp (.here x) (.here y) := by
  rcases c with rfl|l|r
  · exact .inl rfl
  · exact .inr (.inl (.internal l))
  · exact .inr (.inr (.internal r))

theorem past {x y z : Pt S} (a : Lt S x z) (b : Lt S y z) : Cmp x y := by
  induction a generalizing y with
  | internal a => cases b with | internal b => exact base_cmp (S.T.pastLinear a b)
  | enter a => cases b with
    | enter b => exact base_cmp ((S.branch _).property.1 a b)
    | deeper _ _ => exact .inr (.inl (.enter a))
  | deeper k a ih => cases b with
    | enter b => exact .inr (.inr (.enter b))
    | deeper _ b => exact deep_cmp k (ih b)

def Weak (x y : Pt S) := x=y ∨ Lt S x y
theorem weak_trans {x y z : Pt S} (xy : Weak x y) (yz : Weak y z) : Weak x z := by
  rcases xy with rfl|a; exact yz
  rcases yz with rfl|b; exact .inr a; exact .inr (trans a b)

theorem root_weak (x : Pt S) : ∃ a, Weak (.here a) x := by
  cases x with
  | here a => exact ⟨a,.inl rfl⟩
  | next k y => obtain ⟨a,ha⟩ := Attachment.hist_nonempty S.nonempty (S.branch k); exact ⟨a,.inr (.enter ha)⟩

def Spec.tree (S : Spec) : Tree where
  Moment := Pt S
  lt := Lt S
  irrefl := irr
  trans := trans
  pastLinear := past
  commonPast p q := by
    obtain ⟨x,xp⟩ := root_weak p; obtain ⟨y,yq⟩ := root_weak q
    obtain ⟨z,zx,zy⟩ := S.T.commonPast x y
    have lift {x y : S.T.Moment} (h : x=y ∨ S.T.lt x y) : Weak (.here x) (.here y) :=
      h.elim (fun e => .inl (congrArg Pt.here e)) (fun e => .inr (.internal e))
    exact ⟨.here z,weak_trans (lift zx) xp,weak_trans (lift zy) yq⟩

def Spec.layer (S : Spec) : Attachment.System where
  base := S.T
  I := S.K
  branch := S.branch
  fiber _ := S.tree
  touched k := Attachment.hist_nonempty S.nonempty (S.branch k)
  inhabited _ := S.nonempty.elim (fun x => ⟨Pt.here x⟩)

def fold : Attachment.Point S.layer → Pt S
  | .old x => .here x
  | .kid k z => .next k z

def unfoldPt : Pt S → Attachment.Point S.layer
  | .here x => .old x
  | .next k z => .kid k z

theorem unfold_fold (x : Attachment.Point S.layer) : unfoldPt (fold x) = x := by cases x <;> rfl
theorem fold_unfold (x : Pt S) : fold (unfoldPt x) = x := by cases x <;> rfl

theorem fold_lt {x y : Attachment.Point S.layer} (h : Attachment.Edge S.layer x y) : Lt S (fold x) (fold y) := by
  cases h with
  | old l => exact .internal l
  | enter e => exact .enter e
  | kid l => exact .deeper _ l

theorem unfold_lt {x y : Pt S} (h : Lt S x y) : Attachment.Edge S.layer (unfoldPt x) (unfoldPt y) := by
  cases h with
  | internal l => exact .old l
  | enter e => exact .enter e
  | deeper k l => exact .kid l

def unfoldHist (h : S.tree.Hist) : S.layer.tree.Hist := by
  refine ⟨fun x => h.val (fold x),Address.max_from_comp ?_ ?_⟩
  · intro x y hx hy
    have cp := h.property.1 hx hy
    rcases cp with e|l|l
    · exact .inl ((unfold_fold x).symm.trans ((congrArg unfoldPt e).trans (unfold_fold y)))
    · exact .inr (.inl (unfold_fold x ▸ unfold_fold y ▸ unfold_lt l))
    · exact .inr (.inr (unfold_fold y ▸ unfold_fold x ▸ unfold_lt l))
  · intro x hcomp
    apply FO.maximal_comparable h (fold x)
    intro y hy
    obtain e|l|l := hcomp (unfoldPt y) ((Iff.of_eq (congrArg h.val (fold_unfold y))).2 hy)
    · exact .inl ((congrArg fold e).trans (fold_unfold y))
    · exact .inr (.inl (fold_unfold y ▸ fold_lt l))
    · exact .inr (.inr (fold_unfold y ▸ fold_lt l))

def foldHist (h : S.layer.tree.Hist) : S.tree.Hist := by
  refine ⟨fun x => h.val (unfoldPt x),Address.max_from_comp ?_ ?_⟩
  · intro x y hx hy
    rcases h.property.1 hx hy with e|l|l
    · exact .inl ((fold_unfold x).symm.trans ((congrArg fold e).trans (fold_unfold y)))
    · exact .inr (.inl (fold_unfold x ▸ fold_unfold y ▸ fold_lt l))
    · exact .inr (.inr (fold_unfold y ▸ fold_unfold x ▸ fold_lt l))
  · intro x hcomp
    apply FO.maximal_comparable h (unfoldPt x)
    intro y hy
    obtain e|l|l := hcomp (fold y) ((Iff.of_eq (congrArg h.val (unfold_fold y))).2 hy)
    · exact .inl ((congrArg unfoldPt e).trans (unfold_fold y))
    · exact .inr (.inl (unfold_fold y ▸ unfold_lt l))
    · exact .inr (.inr (unfold_fold y ▸ unfold_lt l))

def stay (h : S.T.Hist) (free : ∀ k, S.branch k ≠ h) : S.tree.Hist :=
  foldHist (Attachment.realized (.stay (S:=S.layer) h free))
def pass (k : S.K) (tail : S.tree.Hist) : S.tree.Hist :=
  foldHist (Attachment.realized (.pass (S:=S.layer) k tail))

theorem decompose (h : S.tree.Hist) :
    (∃ b free, stay b free = h) ∨ ∃ k t, pass k t = h := by
  obtain ⟨l,eq⟩ := Attachment.onto_actual (unfoldHist h)
  have inv : foldHist (unfoldHist h) = h := Subtype.ext (funext (fun p =>
    propext (Iff.of_eq (congrArg h.val (fold_unfold p)))))
  have e := (congrArg foldHist eq).trans inv
  cases l with
  | stay b free => exact .inl ⟨b,free,e⟩
  | pass k t => exact .inr ⟨k,t,e⟩

end Ockhamist.Restart

