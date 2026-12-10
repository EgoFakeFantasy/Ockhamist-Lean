import Ockhamist.Spine

namespace Ockhamist.Construction
open Canonical Temporal Address SpineIndex
universe u
variable {M : Model.{u}}
variable (sat : DomainSaturated M) (lc : ∀p : Occ M, ∀ c : Cycle,Holds M c.schema p) (N : CyclicNode M)

section
variable (t : Terminal (outer sat lc N))
noncomputable abbrev locCell (j : J t) := cell sat lc N (address t j)
noncomputable abbrev bottom (j : J t) := (receive N (address t j).val).val

structure HeadData where
  u : Occ M
  on_final : node u.x = bottom sat lc N t none
  i : TimeIndex M
  index : idx u=i
  tr : Track t.hist (locCell sat lc N t none).Origin i (Sub (bottom sat lc N t none)) (fun _=>True)

noncomputable def headData : HeadData sat lc N t := Classical.choice (by
  let e := locCell sat lc N t none
  have accepted : ¬e.Exit t.hist := (local_free_iff sat lc N t.address t.hist).1 t.free
  obtain ⟨i,⟨tr⟩⟩ := e.accepted_local _ accepted
  obtain ⟨x,hx⟩ := Attachment.hist_nonempty e.nonempty t.hist
  let v : Line t.hist := ⟨x,hx⟩
  obtain ⟨p,_,pi,pn⟩ := e.entry_initial (tr.lab v) (tr.lower v)
  have rank : e.rank = bottom sat lc N t none := starter_rank sat lc _
  exact ⟨⟨p,pn.trans rank,i,pi.trans (tr.index v),tr.relow (fun _ => rank ▸ Iff.rfl)⟩⟩)

theorem event_receipt (a : Addr (rules (sourceMacro sat lc) N)) (ev : Event (sourceMacro sat lc))
    (leg : (rules (sourceMacro sat lc) N).legal a.val ev) :
    (cell sat lc N a).Receipt ((outer sat lc N).exit a ev leg) ev.receiver.val := by
  obtain ⟨src,path,bad⟩ := ev; change src=receive N a.val at leg; subst src
  exact source_dest_receipt sat lc _ path bad

structure LeafPay (g : {e : Event (sourceMacro sat lc) // t.address.val e}) (i : TimeIndex M) where
  d : Occ M
  ini : Initial d
  idx_eq : idx d=i
  receiver_eq : node d.x=g.val.receiver.val
  tr : Track (localHist t (.some g)) (locCell sat lc N t (.some g)).Origin i
        (Sub (bottom sat lc N t (.some g))) (fun n=>Strict n g.val.receiver.val)
  bound : EndProfile tr d

noncomputable def leafPay (g : {e : Event (sourceMacro sat lc) // t.address.val e})
    (head : HeadData sat lc N t) : LeafPay sat lc N t g head.i := Classical.choice (by
  let e := locCell sat lc N t (.some g)
  have rn : e.rank=bottom sat lc N t (.some g) := starter_rank sat lc _
  have leg := (next t g).legal
  have eq : g.val.src=receive N (address t (.some g)).val := leg
  have en : e.rank=g.val.rank := rn.trans (congrArg Subtype.val eq.symm)
  have jump : Strict e.rank g.val.receiver.val := en ▸ (sourceMacro sat lc).progress _ _ g.val.exits
  have up := after_event sat N g.property
  obtain ⟨v,vr,vcy⟩ := g.val.receiver.property
  obtain ⟨p,px,pi⟩ := component_at sat head.u v.x (by rw [vr,head.on_final]; exact up)
  obtain ⟨d,dp,dn,ini⟩ := initial_kernel sat p (px ▸ vcy)
  have ranking := dn.trans ((congrArg node px).trans vr)
  have di := (idx_history dp).trans (pi.trans head.index)
  obtain ⟨tr,endp⟩ := e.exit_local (localHist t (.some g)) d ini (ranking ▸ jump)
    (ranking ▸ event_receipt sat lc N _ _ leg)
  let tr' := (tr.reindex di).relow (lo':=Sub (bottom sat lc N t (.some g))) (fun _ => rn ▸ Iff.rfl)
  have ex : ∃w : Track (localHist t (.some g)) e.Origin head.i (Sub (bottom sat lc N t (.some g)))
        (fun n=>Strict n g.val.receiver.val), EndProfile w d := by
    let w : Track (localHist t (.some g)) e.Origin head.i (Sub (bottom sat lc N t (.some g)))
              (fun n=>Strict n g.val.receiver.val) := {
      lab := tr'.lab, here := tr'.here, index := tr'.index, lower := tr'.lower, forward := tr'.forward,
      past := tr'.past, future := fun x q fl hi => tr'.future x q fl (ranking ▸ hi),
      covers := fun q qi lo hi => tr'.covers q qi lo (ranking ▸ hi) }
    exact ⟨w,endp⟩
  obtain ⟨w,pay⟩ := ex; exact ⟨⟨d,ini,di,ranking,w,pay⟩⟩)

end
end Ockhamist.Construction

