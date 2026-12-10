import Ockhamist.FiniteTrack

namespace Ockhamist.Construction.Entry
open Canonical Temporal Cut Restart
universe u
variable {M : Model.{u}} (e : Entry M)

theorem cut_zero_for (j : e.layer.I) (x : (e.after j).point) (p : Occ M)
    (up : Sub (node x.val) (node p.x)) : ZeroAt e.rank (idx p) := by
  obtain ⟨a,⟨wa,ra⟩,ax⟩ := x.property
  have ap : Sub (node a) (node p.x) := ax.elim (fun eq => eq ▸ up) (fun ax => le_trans (time_sub e.sat ax) up)
  exact zero_at_cut_param e.sat e.w e.zero a wa ra p ap

theorem endless_pulse (u : Occ M) (ini : Initial u) (un : node u.x=e.rank)
    (h : e.restart.tree.Hist) (never : Endless h) :
    ∃P : Pulse h e.orgP u, P.Fair := by
  rcases actual_restart h with short|⟨s,rs⟩
  · exact (never short).elim
  · cases rs; exact ⟨_,(e.streamPulse _ ini un s).property⟩

theorem strictGraft (u : Occ M) (ini : Initial u) (un : node u.x=e.rank) (zero : ZeroAt e.rank (idx u))
    (j : e.layer.I) (b : (e.after j).frame.Hist) {hi}
    (t : Track b (fun x => x.val) (idx u) (Strict e.rank) hi) :
    ∃z : Track (Attachment.realized (.pass (S:=e.layer) j b)) e.Origin (idx u) (Sub e.rank) hi,
      ∀ d : Occ M, Strict e.rank (node d.x) → EndProfile t d → EndProfile z d := by
  classical
  obtain ⟨P,fair⟩ := e.endless_pulse u ini un j.val j.property.1
  have ne : Nonempty (Line j.val) := (Attachment.hist_nonempty tree_ne j.val).elim (fun x hx => ⟨⟨x,hx⟩⟩)
  let J := e.strictJoin j b
  have missing (q : Occ M) (qi : idx q=idx u) (nq : Sub (node u.x) (node q.x))
      (notStrict : ¬ Strict e.rank (node q.x)) : Core u q := by
    have below : Sub (node q.x) e.rank := Classical.byContradiction (fun n => notStrict ⟨un ▸ nq,n⟩)
    have nq' : Sub e.rank (node q.x) := un ▸ nq
    have eq : node q.x=e.rank := (node_iff e.sat).2 ⟨(sub_iff e.sat).1 below,(sub_iff e.sat).1 nq'⟩
    exact ⟨zero u q rfl qi un eq,zero q u qi rfl eq un⟩
  let w := J.prepend e.sat u ini P t ne (fun _ l => un ▸ l.1) missing (fun x q c _ => fair x q c)
  let z := w.relow (lo':=Sub e.rank) (fun _ => un ▸ Iff.rfl)
  refine ⟨z,?_⟩
  intro d jump pr x
  let v := Sum.elim P.lab t.lab (J.cut x)
  change Sub (node v.x) (node d.x) ∧ (node v.x=node d.x → Core d v)
  dsimp only [v]
  cases eq : J.cut x with
  | inl y =>
    have yn := (core_rank e.sat (P.core y)).trans un
    change Sub (node (P.lab y).x) (node d.x) ∧ _
    refine ⟨by rw [yn]; exact jump.1,?_⟩
    exact fun bad => (jump.2 ((yn.symm.trans bad) ▸ le_refl _)).elim
  | inr y => exact pr y

theorem strictGood (j : e.layer.I) (b : (e.after j).frame.Hist) (ok : M.allowed ((e.after j).liftHist b)) :
    ∃i, Nonempty (Track (Attachment.realized (.pass (S:=e.layer) j b)) e.Origin i (Sub e.rank) (fun _=>True)) := by
  let t := goodTrack e.sat (e.after j) b (Strict e.rank)
    (fun x hx => strict_trace_range e.sat e.w e.rank j.property.2 _ ((e.after j).lift_touch b) hx) ok
  obtain ⟨x,hx⟩ := Attachment.hist_nonempty (e.after j).nonempty b
  let v : Line b := ⟨x,hx⟩
  obtain ⟨u,ini,ui,un⟩ := e.entry_initial (t.2.lab v) (t.2.lower v).1
  have ux : Sub (node x.val) (node (t.2.lab v).x) := (t.2.here v) ▸ le_refl _
  obtain ⟨z,_⟩ := e.strictGraft u ini un (ui ▸ e.cut_zero_for j x _ ux) j b (t.2.reindex (ui.trans (t.2.index v)).symm)
  exact ⟨_,⟨z⟩⟩

theorem strictOmitted (d : Occ M) (init : Initial d) (jump : Strict e.rank (node d.x))
    (j : e.layer.I) (b : (e.after j).frame.Hist) (lub : Entry.LeafLub (e.after j) b (node d.x)) :
    ∃z : Track (Attachment.realized (.pass (S:=e.layer) j b)) e.Origin (idx d) (Sub e.rank) (fun n=>Strict n (node d.x)),
      EndProfile z d := by
  let t := omittedTrack e.sat (e.after j) b (Strict e.rank)
    (fun x hx => strict_trace_range e.sat e.w _ j.property.2 _ ((e.after j).lift_touch b) hx) d init lub
  obtain ⟨x,hx⟩ := Attachment.hist_nonempty (e.after j).nonempty b
  obtain ⟨u,ini,ui,un⟩ := e.entry_initial d jump.1
  obtain ⟨z,pr⟩ := e.strictGraft u ini un (ui ▸ e.cut_zero_for j x d (lub.1 _ hx)) j b (t.val.reindex ui.symm)
  exact ⟨z.reindex ui,pr d jump t.property⟩

/-- All three accepting patterns in the actual macroblock have complete
strict-future and restricted strict-past type images on the PER-HISTORY
component. The physical point agrees with every point label. -/
theorem accepted_local (H : e.layer.tree.Hist) (ok : ¬e.Exit H) :
    ∃i, Nonempty (Track H e.Origin i (Sub e.rank) (fun _=>True)) := by
  classical
  obtain ⟨c,hc⟩ := Attachment.onto_actual H
  cases hc
  cases c with
  | stay h free =>
    rcases actual_restart h with ⟨xs,b,f,rfl⟩|⟨s,rfl⟩
    · have legal : M.allowed (e.core.liftHist b) := Classical.byContradiction
        (fun bad => ok (.inl ⟨_,free,b,rfl,⟨xs,f,rfl⟩,bad⟩))
      obtain ⟨i,⟨tr⟩⟩ := e.finiteGood b f legal xs
      exact ⟨i,⟨(e.outerMap _ free).lift tr⟩⟩
    · have no : ¬ e.Rises := fun yes => free ⟨endlessHist s,no_finite_stream s,yes⟩ rfl
      let t := e.bareStream s no
      exact ⟨_,⟨(e.outerMap _ free).lift t.2⟩⟩
  | pass j b =>
    exact e.strictGood j b (Classical.byContradiction (fun bad => ok (.inr ⟨j,b,rfl,bad⟩)))

/-- The two exiting patterns get one common component chosen from the FINAL
terminal above their receiver D. No need to predict that parameter at exit. -/
theorem exit_local (H : e.layer.tree.Hist) (d : Occ M) (ini : Initial d)
    (jump : Strict e.rank (node d.x)) (receipt : e.Receipt H (node d.x)) :
    ∃z : Track H e.Origin (idx d) (Sub e.rank) (fun n=>Strict n (node d.x)), EndProfile z d := by
  rcases receipt with ⟨h,free,b,rfl,⟨xs,f,rfl⟩,_,l⟩|⟨j,b,rfl,_,l⟩
  · obtain ⟨t,en⟩ := e.finiteOmitted d ini jump b f l xs
    exact ⟨(e.outerMap _ free).lift t,(e.outerMap _ free).lift_end t d en⟩
  · exact e.strictOmitted d ini jump j b l

end Ockhamist.Construction.Entry

