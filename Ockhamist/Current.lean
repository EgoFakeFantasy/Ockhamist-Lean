import Ockhamist.Embeds

namespace Ockhamist.Construction
open Canonical Temporal Cut Restart
universe u v
variable {M : Model.{u}} {T : Tree.{v}}

theorem original_on_copy (sat : DomainSaturated M) (A : Anchors M.tree) (b : A.frame.Hist)
    (lo : Node M → Prop) (range : CutRange A b lo) (ok : M.allowed (A.liftHist b))
    {h : T.Hist} {o : T.Moment → M.tree.Moment} (C : FinalCopy b h (fun x=>x.val) o)
    (x : Line b) (q : Occ M) (eqx : x.val.val=q.x) (eqh : A.liftHist b=q.h)
    {i low} (t : Track h o i low (fun _=>True)) : SameType (t.lab (C.put x)) q := by
  let L := goodTrack sat A b lo range ok
  have eq : L.2.lab x=q := eq_of_occ ((L.2.here x).trans eqx) (show (L.2.lab x).h=q.h from eqh)
  exact type_sym (eq ▸ suffix_unique sat C L.2 t x)

namespace Entry
variable (e : Entry M)

theorem inject_origin (xs : List e.restart.K) (p : Pt e.restart) :
    e.orgP (injectWord xs p)=e.orgP p := by
  induction xs with | nil => rfl | cons k xs ih => exact ih

/-- At EVERY real point of the macroblock and for EVERY original type over
that very point, a truly accepting actual history realizes it. Moreover
it works for *any* choice of a full-future track on that history, not just
a specially preselected label for that particular witness. -/
theorem current_onto (p : e.layer.tree.Moment) (q : Occ M) (qx : q.x=e.Origin p) :
    ∃ H : e.layer.tree.Hist, ¬e.Exit H ∧ ∃ hx : H.val p,
      ∀ i lo (t : Track H e.Origin i lo (fun _=>True)), SameType (t.lab ⟨p,hx⟩) q := by
  cases p with
  | old z =>
    obtain ⟨xs,x,rfl⟩ := word_every_point z
    have xq : q.x=x.val := qx.trans (e.inject_origin xs (.here x))
    have hx : q.h.val x.val := xq ▸ q.through
    let touch : e.core.Touch q.h := ⟨x,hx⟩
    let b := e.core.restrict q.h touch
    have eqh : e.core.liftHist b=q.h := e.core.lift_restrict _ _
    have ok : M.allowed (e.core.liftHist b) := eqh ▸ q.allowed
    let f := e.good_free b ok
    let free := e.free_good_word b f xs
    let C := ((e.stayCopy b f).comp (e.wordCopy (stay b f) xs)).comp (e.outerCopy _ free)
    let v : Line b := ⟨x,hx⟩
    have atP : (C.put v).val=.old (injectWord xs (.here x)) :=
      congrArg Attachment.Point.old (e.wordPut _ xs ((e.stayCopy b f).put v))
    have member := (C.put v).property
    rw [atP] at member
    refine ⟨_,e.accept_word b ok f xs,member,?_⟩
    intro i lo t
    have samePt : C.put v=⟨.old (injectWord xs (.here x)),member⟩ := Subtype.ext atP
    exact samePt ▸ original_on_copy e.sat e.core b (Sub e.rank)
      (fun y hy => cyclic_trace_range e.sat e.w e.cyclic _ (e.core.lift_touch b) hy) ok C v q xq.symm eqh t
  | kid j x =>
    have xq : q.x=x.val := qx
    have hx : q.h.val x.val := xq ▸ q.through
    let A := e.after j
    let touch : A.Touch q.h := ⟨x,hx⟩
    let b := A.restrict q.h touch
    have eqh : A.liftHist b=q.h := A.lift_restrict _ _
    have ok : M.allowed (A.liftHist b) := eqh ▸ q.allowed
    let C := e.strictCopy j b
    let v : Line b := ⟨x,hx⟩
    refine ⟨_,e.accept_strict j b ok,(C.put v).property,?_⟩
    intro i lo t
    exact original_on_copy e.sat A b (Strict e.rank)
      (fun y hy => strict_trace_range e.sat e.w _ j.property.2 _ (A.lift_touch b) hy) ok C v q xq.symm eqh t

end Entry
end Ockhamist.Construction

