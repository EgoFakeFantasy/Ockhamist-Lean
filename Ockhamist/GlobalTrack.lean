import Ockhamist.Pay

namespace Ockhamist.Construction
open Canonical Temporal Address SpineIndex
universe u
variable {M : Model.{u}}
variable (sat : DomainSaturated M) (lc : ∀p : Occ M,∀ c : Cycle,Holds M c.schema p) (N : CyclicNode M)
variable (t : Terminal (outer sat lc N))

def paid : J t → Node M → Prop
  | none,_ => True
  | some g,n => Strict n g.val.receiver.val

theorem after_prior (g : {e : Event (sourceMacro sat lc) // t.address.val e}) (k : J t)
    (lt : rel t (.some g) k) : Sub g.val.receiver.val (bottom sat lc N t k) := by
  cases k with
  | none => exact after_event sat N g.property
  | some f => exact after_event sat N (C:=cut t.address f.val) (e:=g.val) ⟨g.property,lt⟩

theorem addr_mono (j k : J t) (lt : rel t j k) : Sub (bottom sat lc N t j) (bottom sat lc N t k) := by
  cases j with
  | none => cases k <;> exact False.elim lt
  | some g =>
    have leg : g.val.src=receive N (address t (.some g)).val := (next t g).legal
    have up : Sub g.val.src.val g.val.receiver.val := ((sourceMacro sat lc).progress _ _ g.val.exits).1
    have first : Sub (bottom sat lc N t (.some g)) g.val.receiver.val := (show g.val.src.val=bottom sat lc N t (.some g) from congrArg Subtype.val leg) ▸ up
    exact le_trans first (after_prior sat lc N t g k lt)

noncomputable def actualTour : Tour (trace t) (physical sat lc N) N.val (headData sat lc N t).i := by
  classical
  let hd := headData sat lc N t
  let lab : (j : J t) → Track (localHist t j) (locCell sat lc N t j).Origin hd.i
        (Sub (bottom sat lc N t j)) (paid sat lc N t j)
      | none => hd.tr
      | some g => (leafPay sat lc N t g hd).tr
  refine {
    J := J t, frame := fun j => (locCell sat lc N t j).layer.tree,
    line := localHist t, physical := fun j => (locCell sat lc N t j).Origin,
    low := bottom sat lc N t, hi := paid sat lc N t, track := lab,
    place := insert t, inject := inj t, onto := SpineIndex.onto t,
    here := fun _ _ => rfl, localOrd := within t, lt := rel t, compare := SpineIndex.compare t,
    across := SpineIndex.across t, root_low := fun j => root_under_receive sat N (address t j),
    lower_mono := addr_mono sat lc N t, edge := ?_, windows := ?_ }
  · intro j k lt; cases j with
    | none => cases k <;> exact False.elim lt
    | some g =>
      let p := leafPay sat lc N t g hd
      exact ⟨p.d,p.ini,p.idx_eq,p.receiver_eq ▸ after_prior sat lc N t g k lt,
        fun n => p.receiver_eq ▸ Iff.rfl,p.bound⟩
  · intro q qi inRoot
    by_cases last : Sub (bottom sat lc N t none) (node q.x)
    · exact ⟨none,last,trivial⟩
    · have cmp := rank_comparable sat (qi.trans hd.index.symm)
      have strict : Strict (node q.x) (bottom sat lc N t none) := ⟨(hd.on_final ▸ cmp).resolve_right last,last⟩
      obtain ⟨ev,mem,lo,hi⟩ := no_skipped_interval sat N t.address _ inRoot strict
      let g : {e : Event (sourceMacro sat lc) // t.address.val e} := ⟨ev,mem⟩
      have src : ev.src=receive N (address t (.some g)).val := (next t g).legal
      exact ⟨.some g,(show ev.rank=bottom sat lc N t (.some g) from congrArg Subtype.val src) ▸ lo,hi⟩

/-- Full rather than bundled temporal representation of EVERY relative
history: choose a single terminal parameter once, then use all (possibly
transfinitely many) earlier exits. The returned map pays strict F/P on
that history itself. -/
theorem all_relative_tracks (h : (outer sat lc N).tree.Hist) :
    ∃i, Nonempty (Track h (physical sat lc N) i (Sub N.val) (fun _=>True)) := by
  obtain ⟨t,rfl⟩ := Address.all_actual h
  exact ⟨_,⟨(actualTour sat lc N t).assemble sat⟩⟩

end Ockhamist.Construction

