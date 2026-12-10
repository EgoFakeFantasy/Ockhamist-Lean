import Ockhamist.Graft

namespace Ockhamist.Construction
open Canonical Temporal
universe u
variable {M : Model.{u}} (sat : DomainSaturated M)
    (lc : ∀p : Occ M,∀ c : Cycle,Holds M c.schema p) (seed : Occ M)

abbrev Missing (M : Model) := {b : M.tree.Hist // ¬ M.allowed b}

noncomputable def omittedNode (j : Missing M) : CyclicNode M :=
  let yes := omitted_receiver sat j.val j.property (Attachment.hist_nonempty ⟨seed.x⟩ j.val)
  ⟨node yes.choose.x,yes.choose,rfl,yes.choose_spec.1⟩

theorem omitted_lub (j : Missing M) : HistLub j.val (omittedNode sat seed j).val :=
  (omitted_receiver sat j.val j.property (Attachment.hist_nonempty ⟨seed.x⟩ j.val)).choose_spec.2.1

noncomputable def fullSystem : Attachment.System where
  base := M.tree
  I := Missing M
  branch := Subtype.val
  touched j := Attachment.hist_nonempty ⟨seed.x⟩ j.val
  fiber j := (outer sat lc (omittedNode sat seed j)).tree
  inhabited j :=
    let B := outer sat lc (omittedNode sat seed j)
    (B.inhabited (Address.root _)).elim (fun y => ⟨Address.Pt.pt (Address.root _) y⟩)

noncomputable def orig : (fullSystem sat lc seed).tree.Moment → M.tree.Moment
  | .old x => x
  | .kid j y => physical sat lc (omittedNode sat seed j) y

noncomputable def goodRootCopy (p : Occ M) :
    FinalCopy p.h (Attachment.realized (.stay (S:=fullSystem sat lc seed) p.h
      (fun j eq => j.property ((show j.val=p.h from eq) ▸ p.allowed)))) id (orig sat lc seed) :=
  graftStayCopy (orig sat lc seed) id _ _ (fun _=>rfl)

noncomputable def capCopy (j : Missing M) (b : (outer sat lc (omittedNode sat seed j)).tree.Hist) :
    FinalCopy b (Attachment.realized (.pass (S:=fullSystem sat lc seed) j b))
      (physical sat lc (omittedNode sat seed j)) (orig sat lc seed) :=
  graftPassCopy (orig sat lc seed) (fun j => physical sat lc (omittedNode sat seed j)) j b (fun _=>rfl)

theorem all_full_tracks (h : (fullSystem sat lc seed).tree.Hist) :
    ∃i, Nonempty (Track h (orig sat lc seed) i (fun _=>True) (fun _=>True)) := by
  classical
  let S := fullSystem sat lc seed
  obtain ⟨c,rfl⟩ := Attachment.onto_actual h
  cases c with
  | stay b free =>
    have ok : M.allowed b := Classical.byContradiction (fun no => free ⟨b,no⟩ rfl)
    obtain ⟨x,hx⟩ := Attachment.hist_nonempty ⟨seed.x⟩ b
    let p : Occ M := ⟨x,b,ok,hx⟩
    let z := uncutGood sat p
    let F := graftStayMap (S:=S) (orig sat lc seed) id b free (fun _=>rfl)
    exact ⟨_,⟨F.lift z⟩⟩
  | pass j b =>
    let D := omittedNode sat seed j
    obtain ⟨i,⟨R⟩⟩ := all_relative_tracks sat lc D b
    obtain ⟨x,hx⟩ := Attachment.hist_nonempty (S.inhabited j) b
    let v : Line b := ⟨x,hx⟩
    obtain ⟨b0,en,cy⟩ := D.property
    obtain ⟨p,px,pi⟩ := component_at sat (R.lab v) b0.x (by rw [en]; exact R.lower v)
    obtain ⟨d,dh,dn,ini⟩ := initial_kernel sat p (px ▸ cy)
    have rd : node d.x=D.val := dn.trans ((congrArg node px).trans en)
    have di := (idx_history dh).trans (pi.trans (R.index v))
    let left := uncutBoundary sat j.val d ini (rd ▸ omitted_lub sat seed j)
    let right := (R.reindex di.symm).relow (lo':=Sub (node d.x)) (fun _=> rd ▸ Iff.rfl)
    let J := graftJoin (S:=S) (orig sat lc seed) id (fun j=>physical sat lc (omittedNode sat seed j)) j b
      (fun _=>rfl) (fun _=>rfl)
    exact ⟨_,⟨J.finish sat d ini left.val left.property right⟩⟩

/-- Full current-history surjectivity, strong enough for arbitrary
implementations of the (already constructed) temporal tracks. -/
theorem full_current_onto (p : (fullSystem sat lc seed).tree.Moment) (q : Occ M) (qx : q.x=orig sat lc seed p) :
    ∃h : (fullSystem sat lc seed).tree.Hist, ∃hx : h.val p,
      ∀i lo (tr : Track h (orig sat lc seed) i lo (fun _=>True)), SameType (tr.lab ⟨p,hx⟩) q := by
  cases p with
  | old x =>
    have qx' : q.x=x := qx
    subst x
    let C := goodRootCopy sat lc seed q
    let v : Line q.h := ⟨q.x,q.through⟩
    refine ⟨_,(C.put v).property,?_⟩
    intro i lo tr
    have eq : (uncutGood sat q).lab v=q := eq_of_occ rfl rfl
    have yes := suffix_unique sat C (uncutGood sat q) tr v
    rw [eq] at yes; exact type_sym yes
  | kid j y =>
    let D := omittedNode sat seed j
    obtain ⟨b,hy,hit⟩ := address_current_onto sat lc D y q qx
    obtain ⟨k,⟨r⟩⟩ := all_relative_tracks sat lc D b
    let C := capCopy sat lc seed j b
    let v : Line b := ⟨y,hy⟩
    refine ⟨_,(C.put v).property,?_⟩
    intro i lo tr
    exact typetrans (type_sym (suffix_unique sat C r tr v)) (hit _ _ r)

end Ockhamist.Construction

