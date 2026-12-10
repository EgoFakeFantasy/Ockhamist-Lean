import Ockhamist.MacroLabels

namespace Ockhamist.Construction
open Canonical Temporal
universe u v w
variable {M : Model.{u}} {A : Tree.{v}} {T : Tree.{w}}

/-- A map of a source line into its actual future-closed copy inside a
second line. Images upstream of this copy are intentionally unrestricted. -/
structure FinalCopy (a : A.Hist) (b : T.Hist)
    (oa : A.Moment → M.tree.Moment) (ob : T.Moment → M.tree.Moment) where
  put : Line a → Line b
  here : ∀x, ob (put x).val=oa x.val
  forward : ∀x y, A.lt x.val y.val → T.lt (put x).val (put y).val
  reflects : ∀x z, T.lt (put x).val z.val → ∃ y, A.lt x.val y.val ∧ put y=z

/-- Formula truth of the original occurrence at x for strict F is exactly
truth of the inner formula at some strictly later label ON THIS LINE. -/
theorem temporal_read {a : A.Hist} {oa : A.Moment → M.tree.Moment} {i lo}
    (t : Track a oa i lo (fun _=>True)) (x : Line a) (f : Form) :
    Holds M (.future f) (t.lab x) ↔ ∃y : Line a, A.lt x.val y.val ∧ Holds M f (t.lab y) := by
  constructor
  · rintro ⟨q,xq,qf⟩
    obtain ⟨y,xy,eq⟩ := t.future x q (real_flow xq) trivial
    exact ⟨y,xy,(eq f).2 qf⟩
  · rintro ⟨y,xy,yes⟩; exact t.forward x y xy f yes

/-- Future colour separation shows uniqueness of every accepted label on
an actual suffix, even if other pieces were constructed with completely
different witnesses, indices, or physical *past*. This is essential to
prove that an explicitly constructed current-history witness also works
for the globally chosen label function, without unique-choice assumptions. -/
theorem suffix_unique (sat : DomainSaturated M) {a : A.Hist} {b : T.Hist}
    {oa : A.Moment → M.tree.Moment} {ob : T.Moment → M.tree.Moment}
    (C : FinalCopy a b oa ob) {i j la lb}
    (t : Track a oa i la (fun _=>True)) (v : Track b ob j lb (fun _=>True)) (x : Line a) :
    SameType (t.lab x) (v.lab (C.put x)) := by
  apply frag_separates sat
  intro f; induction f generalizing x with
  | base f => exact dia_settled ((t.here x).trans ((C.here x).symm.trans (v.here (C.put x)).symm)) f
  | bot => exact Iff.rfl
  | neg f ih => exact not_congr (ih x)
  | and f g ih ik => exact and_congr (ih x) (ik x)
  | fut f ih =>
    rw [show (Frag.fut f).tr=.future f.tr from rfl,temporal_read t,temporal_read v]
    constructor
    · rintro ⟨y,xy,yf⟩; exact ⟨C.put y,C.forward x y xy,(ih y).1 yf⟩
    · rintro ⟨z,xz,zf⟩
      obtain ⟨y,xy,rfl⟩ := C.reflects x z xz
      exact ⟨y,xy,(ih y).2 zf⟩

def FinalCopy.comp {B : Tree} {a : A.Hist} {b : B.Hist} {c : T.Hist}
    {oa : A.Moment → M.tree.Moment} {ob : B.Moment → M.tree.Moment} {oc : T.Moment → M.tree.Moment}
    (f : FinalCopy a b oa ob) (g : FinalCopy b c ob oc) : FinalCopy a c oa oc where
  put x := g.put (f.put x)
  here x := (g.here _).trans (f.here x)
  forward x y xy := g.forward _ _ (f.forward x y xy)
  reflects := by
    intro x z xz
    obtain ⟨v,uv,rfl⟩ := g.reflects (f.put x) z xz
    obtain ⟨y,xy,rfl⟩ := f.reflects x v uv
    exact ⟨y,xy,rfl⟩

end Ockhamist.Construction

