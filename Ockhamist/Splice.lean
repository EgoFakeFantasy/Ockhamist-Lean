import Ockhamist.Pulse

namespace Ockhamist.Construction
open Canonical Temporal
universe u v
variable {M : Model.{u}} {A B T : Tree.{v}}

def seqLt {a : A.Hist} {b : B.Hist} : Sum (Line a) (Line b) → Sum (Line a) (Line b) → Prop
  | .inl x,.inl y => A.lt x.val y.val
  | .inr x,.inr y => B.lt x.val y.val
  | .inl _,.inr _ => True
  | .inr _,.inl _ => False

/-- An actual line order-isomorphic to the ordered sum of two actual
line pieces, with the original physical moment preserved. -/
structure Joined (a : A.Hist) (b : B.Hist) (h : T.Hist)
    (oa : A.Moment → M.tree.Moment) (ob : B.Moment → M.tree.Moment) (org : T.Moment → M.tree.Moment) where
  cut : Line h → Sum (Line a) (Line b)
  onto : ∀ t, ∃ x, cut x=t
  before : ∀ x y, T.lt x.val y.val ↔ seqLt (cut x) (cut y)
  origin : ∀ x, org x.val=Sum.elim (fun y : Line a => oa y.val) (fun y : Line b => ob y.val) (cut x)

namespace Joined
variable {a : A.Hist} {b : B.Hist} {h : T.Hist}
    {oa : A.Moment → M.tree.Moment} {ob : B.Moment → M.tree.Moment} {org : T.Moment → M.tree.Moment}
    (J : Joined a b h oa ob org)

noncomputable def left (x : Line a) : Line h := (J.onto (.inl x)).choose
noncomputable def right (x : Line b) : Line h := (J.onto (.inr x)).choose
@[simp] theorem cut_left (x : Line a) : J.cut (J.left x)=.inl x := (J.onto (.inl x)).choose_spec
@[simp] theorem cut_right (x : Line b) : J.cut (J.right x)=.inr x := (J.onto (.inr x)).choose_spec

/-- The right-hand fragment pays for its own active ranks. All remaining
types in the entry range are initial types and their STRICT futures are
actually visited in the left piece. For the finite restart case there are
no missing ranks at all; for a strict-cut graft the left piece is an actual
fair infinite pure stream. -/
noncomputable def prepend (sat : DomainSaturated M) (u : Occ M) (ini : Initial u)
    (P : Pulse a oa u) {lo hi : Node M → Prop} (R : Track b ob (idx u) lo hi)
    (leftNe : Nonempty (Line a))
    (range : ∀ N, lo N → Sub (node u.x) N)
    (miss : ∀ q : Occ M, idx q=idx u → Sub (node u.x) (node q.x) → ¬ lo (node q.x) → Core u q)
    (later : ∀ (x : Line a) (q : Occ M), Core u q → ¬lo (node q.x) →
      ∃y : Line a, A.lt x.val y.val ∧ SameType (P.lab y) q) :
    Track h org (idx u) (Sub (node u.x)) hi := by
  classical
  let lab (x : Line h) := Sum.elim P.lab R.lab (J.cut x)
  have L {x y} (e : J.cut x=.inl y) : lab x=P.lab y := by simp [lab,e]
  have R' {x y} (e : J.cut x=.inr y) : lab x=R.lab y := by simp [lab,e]
  have corei (y : Line a) := (flow_rank sat (P.core y).2).1
  have beforeRight (x : Line a) (y : Line b) : Flow (P.lab x) (R.lab y) :=
    flow_trans (P.core x).2 ((ini.all_future _).2 ⟨(R.index y).symm,range _ (R.lower y)⟩)
  refine ⟨lab,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x; rw [J.origin x]
    cases e : J.cut x with
    | inl y => exact L e ▸ P.here y
    | inr y => exact R' e ▸ R.here y
  · intro x; cases e : J.cut x with
    | inl y => exact L e ▸ corei y
    | inr y => exact R' e ▸ R.index y
  · intro x; cases e : J.cut x with
    | inl y => exact L e ▸ (flow_rank sat (P.core y).1).2
    | inr y => exact R' e ▸ range _ (R.lower y)
  · intro x y xy
    have c := (J.before _ _).1 xy
    cases ex : J.cut x with
    | inl v => cases ey : J.cut y with
      | inl w => exact L ex ▸ L ey ▸ flow_trans (P.core v).2 (P.core w).1
      | inr w => exact L ex ▸ R' ey ▸ beforeRight v w
    | inr v => cases ey : J.cut y with
      | inl w => exact (show False by simpa [ex,ey,seqLt] using c).elim
      | inr w => exact R' ex ▸ R' ey ▸ R.forward _ _ (by simpa [ex,ey,seqLt] using c)
  · intro x q fr qr
    cases ex : J.cut x with
    | inl v =>
      have flow : Flow q u := flow_trans (show Flow q (P.lab v) from L ex ▸ fr) (P.core v).2
      have co := ((ini.all_past q).1 flow).2.resolve_left (fun st => st.2 qr)
      obtain ⟨w,wv,same⟩ := P.past v q co
      refine ⟨J.left w,(J.before _ _).2 ?_,L (J.cut_left w) ▸ same⟩
      rw [J.cut_left,ex]; exact wv
    | inr v =>
      by_cases paid : lo (node q.x)
      · obtain ⟨w,wv,same⟩ := R.past v q (R' ex ▸ fr) paid
        refine ⟨J.right w,(J.before _ _).2 ?_,R' (J.cut_right w) ▸ same⟩
        rw [J.cut_right,ex]; exact wv
      · have cq := miss q ((flow_rank sat fr).1.trans (R' ex ▸ R.index v)) qr paid
        obtain ⟨w,_,same⟩ := P.past (Classical.choice leftNe) q cq
        refine ⟨J.left w,(J.before _ _).2 ?_,L (J.cut_left w) ▸ same⟩
        rw [J.cut_left,ex]; trivial
  · intro x q fr qh
    cases ex : J.cut x with
    | inl v =>
      have flow := flow_trans (P.core v).1 (show Flow (P.lab v) q from L ex ▸ fr)
      obtain ⟨qi,rq⟩ := (ini.all_future q).1 flow
      by_cases paid : lo (node q.x)
      · obtain ⟨w,same⟩ := R.covers q qi.symm paid qh
        refine ⟨J.right w,(J.before _ _).2 ?_,R' (J.cut_right w) ▸ same⟩
        rw [ex,J.cut_right]; trivial
      · obtain ⟨w,vw,same⟩ := later v q (miss q qi.symm rq paid) paid
        refine ⟨J.left w,(J.before _ _).2 ?_,L (J.cut_left w) ▸ same⟩
        rw [ex,J.cut_left]; exact vw
    | inr v =>
      obtain ⟨w,vw,same⟩ := R.future v q (R' ex ▸ fr) qh
      refine ⟨J.right w,(J.before _ _).2 ?_,R' (J.cut_right w) ▸ same⟩
      rw [ex,J.cut_right]; exact vw
  · intro q qi rq qh
    by_cases paid : lo (node q.x)
    · obtain ⟨w,same⟩ := R.covers q qi paid qh
      exact ⟨J.right w,R' (J.cut_right w) ▸ same⟩
    · obtain ⟨w,_,same⟩ := P.past (Classical.choice leftNe) q (miss q qi rq paid)
      exact ⟨J.left w,L (J.cut_left w) ▸ same⟩

end Joined
end Ockhamist.Construction

