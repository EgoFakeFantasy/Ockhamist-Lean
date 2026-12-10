import Ockhamist.RestartUnique

namespace Ockhamist.Construction
open Canonical Temporal Cut Restart
universe u
variable {M : Model.{u}}

/-- Every local object used here is constructed from a single source
occurrence; it is not a supplied global full model or a completion cap. -/
structure Entry (M : Model) where
  sat : DomainSaturated M
  w : Occ M
  cyclic : Before w.x w.x
  zero : ZeroAt (node w.x) (idx w)

namespace Entry
variable (e : Entry M)
abbrev core := cyclicAnchors e.sat e.w e.cyclic
abbrev rank := node e.w.x

def Pure (b : e.core.frame.Hist) := (¬ M.allowed (e.core.liftHist b)) ∧
  ∀ x : e.core.point, b.val x → node x.val=e.rank

def restart : Spec where
  T := e.core.frame
  nonempty := e.core.nonempty
  K := {b : e.core.frame.Hist // e.Pure b}
  branch b := b.val

def Rises := ∃ y, e.w.h.val y ∧ Strict e.rank (node y)

def layer : Attachment.System where
  base := e.restart.tree
  I := {h : e.restart.tree.Hist // Endless h ∧ e.Rises}
  branch h := h.val
  fiber i := (strictAnchors e.w e.rank i.property.2).frame
  touched h := Attachment.hist_nonempty Restart.tree_ne h.val
  inhabited i := (strictAnchors e.w e.rank i.property.2).nonempty

abbrev after (j : e.layer.I) := strictAnchors e.w e.rank j.property.2

def Finish (h : e.restart.tree.Hist) (b : e.core.frame.Hist) :=
  ∃ (xs : List e.restart.K) (free : ∀j, e.restart.branch j ≠ b), word xs (stay b free) = h

/-- Exactly the two genuinely advancing kinds B1/B2: finite pure segments
then a non-good core leaf, or infinitely many pure segments then a non-good
strict-cut leaf. A bare infinite pure history is NOT marked as an exit. -/
def Exit (H : e.layer.tree.Hist) :=
  (∃ (h : e.restart.tree.Hist) (free : ∀j,e.layer.branch j ≠ h) (b : e.core.frame.Hist),
     Attachment.realized (.stay (S:=e.layer) h free)=H ∧ e.Finish h b ∧ ¬ M.allowed (e.core.liftHist b))
  ∨ (∃ (j : e.layer.I) (b : (e.after j).frame.Hist),
     Attachment.realized (.pass (S:=e.layer) j b)=H ∧ ¬ M.allowed ((e.after j).liftHist b))

def Origin : e.layer.tree.Moment → M.tree.Moment
  | .old x => (Restart.origin x).val
  | .kid _ x => x.val

theorem nonempty : Nonempty e.layer.tree.Moment :=
  (Restart.tree_ne (S:=e.restart)).elim (fun z => ⟨Attachment.Point.old z⟩)

/-- An open macro-exit has an ACTUAL cyclic receiver which strictly raises
the entry condensation node. Neither case assumes a completed higher cap. -/
theorem receiver (H : e.layer.tree.Hist) (bad : e.Exit H) : ∃ D : CyclicNode M, Strict e.rank D.val := by
  classical
  rcases bad with ⟨h,_free,b,_eq,⟨_xs,nonpure,_⟩,missing⟩|⟨j,b,_,missing⟩
  · have notpure : ¬ e.Pure b := fun pb => nonpure ⟨b,pb⟩ rfl
    have escaping : ∃ x : e.core.point, b.val x ∧ node x.val≠e.rank := by
      apply Classical.byContradiction; intro stuck; apply notpure
      exact ⟨missing,fun x hx => Classical.byContradiction (fun ne => stuck ⟨x,hx,ne⟩)⟩
    obtain ⟨x,hx,notE⟩ := escaping
    have ex : Strict e.rank (node x.val) := ⟨cyclic_inside e.sat e.w e.cyclic x.property,
      fun back => notE ((node_iff e.sat).2 ⟨(sub_iff e.sat).1 back,
        (sub_iff e.sat).1 (cyclic_inside e.sat e.w e.cyclic x.property)⟩)⟩
    obtain ⟨t,cy,ub,_,_⟩ := cut_receiver e.sat e.core b missing (Sub e.rank)
      (fun x hx => cyclic_trace_range e.sat e.w e.cyclic _ (e.core.lift_touch b) hx)
    exact ⟨⟨node t.x,t,rfl,cy⟩,lt_le ex (ub _ hx)⟩
  · obtain ⟨x,hx⟩ := Attachment.hist_nonempty (e.after j).nonempty b
    have ex := strict_inside e.sat e.w e.rank j.property.2 x.property
    obtain ⟨t,cy,ub,_,_⟩ := cut_receiver e.sat (e.after j) b missing (Strict e.rank)
      (fun x hx => strict_trace_range e.sat e.w e.rank j.property.2 _ ((e.after j).lift_touch b) hx)
    exact ⟨⟨node t.x,t,rfl,cy⟩,lt_le ex (ub _ hx)⟩

end Entry
end Ockhamist.Construction

