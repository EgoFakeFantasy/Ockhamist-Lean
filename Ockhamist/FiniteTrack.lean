import Ockhamist.Transfer

namespace Ockhamist.Construction
open Canonical Temporal Cut Restart
universe u v
variable {M : Model.{u}} {T : Tree.{v}}

def Track.relow {h : T.Hist} {o : T.Moment → M.tree.Moment} {i lo lo' hi}
    (t : Track h o i lo hi) (ok : ∀n,lo n↔lo' n) : Track h o i lo' hi where
  lab := t.lab
  here := t.here
  index := t.index
  lower x := (ok _).1 (t.lower x)
  forward := t.forward
  past x q f l := t.past x q f ((ok _).2 l)
  future := t.future
  covers q qi l r := t.covers q qi ((ok _).2 l) r

def Track.reindex {h : T.Hist} {o : T.Moment → M.tree.Moment} {i j lo hi}
    (t : Track h o i lo hi) (ij : i=j) : Track h o j lo hi where
  lab := t.lab
  here := t.here
  index x := (t.index x).trans ij
  lower := t.lower
  forward := t.forward
  past := t.past
  future := t.future
  covers q qj l r := t.covers q (qj.trans ij.symm) l r

namespace Entry
variable (e : Entry M)

theorem onePure (u : Occ M) (ini : Initial u) (un : node u.x=e.rank) (k : e.restart.K)
    (h : e.restart.tree.Hist) {hi} (t : Track h e.orgP (idx u) (Sub e.rank) hi) :
    ∃ tr : Track (pass k h) e.orgP (idx u) (Sub e.rank) hi,
      ∀ d : Occ M, Strict e.rank (node d.x) → EndProfile t d → EndProfile tr d := by
  let P := e.purePulse u ini un k
  let J := e.restartJoin k h
  have ne : Nonempty (Line k.val) := (Attachment.hist_nonempty e.core.nonempty k.val).elim (fun x hx => ⟨⟨x,hx⟩⟩)
  let w := J.prepend e.sat u ini P t ne (fun _ l => un ▸ l)
    (fun _ _ l n => (n (un ▸ l)).elim)
    (fun _ q c n => (n (un ▸ (flow_rank e.sat c.1).2)).elim)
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
    change node (P.lab y).x=node d.x → _
    exact fun bad => (jump.2 ((yn.symm.trans bad) ▸ le_refl _)).elim
  | inr y => exact pr y

theorem finiteTrack (u : Occ M) (ini : Initial u) (un : node u.x=e.rank)
    (b : e.core.frame.Hist) (free : ∀k,e.restart.branch k≠b) {hi}
    (t : Track b (fun x=>x.val) (idx u) (Sub e.rank) hi) (xs : List e.restart.K) :
    ∃ tr : Track (word xs (stay b free)) e.orgP (idx u) (Sub e.rank) hi,
      ∀ d : Occ M, Strict e.rank (node d.x) → EndProfile t d → EndProfile tr d := by
  induction xs with
  | nil => exact ⟨(e.stayMap b free).lift t,fun d _ pr => (e.stayMap b free).lift_end t d pr⟩
  | cons k xs ih =>
    obtain ⟨w,ends⟩ := ih
    obtain ⟨z,keep⟩ := e.onePure u ini un k _ w
    exact ⟨z,fun d j p => keep d j (ends d j p)⟩

/-- An accepted finite restart word is completely labelled for strict F/P:
the terminal actual legal leaf supplies all types required above the entry.
All earlier pure segments are read in THIS legal leaf's own component. -/
theorem finiteGood (b : e.core.frame.Hist) (free : ∀k,e.restart.branch k≠b)
    (ok : M.allowed (e.core.liftHist b)) (xs : List e.restart.K) :
    ∃i, Nonempty (Track (word xs (stay b free)) e.orgP i (Sub e.rank) (fun _=>True)) := by
  let t := goodTrack e.sat e.core b (Sub e.rank)
    (fun x hx => cyclic_trace_range e.sat e.w e.cyclic _ (e.core.lift_touch b) hx) ok
  obtain ⟨y,hy⟩ := Attachment.hist_nonempty e.core.nonempty b
  let v : Line b := ⟨y,hy⟩
  obtain ⟨u,init,ui,un⟩ := e.entry_initial (t.2.lab v) (t.2.lower v)
  have same := ui.trans (t.2.index v)
  obtain ⟨z,_⟩ := e.finiteTrack u init un b free (t.2.reindex same.symm) xs
  exact ⟨_,⟨z⟩⟩

/-- For an omitted terminal leaf the terminal parameter is arbitrary, but
fixed BEFORE labelling the whole finite pure prefix. -/
theorem finiteOmitted (d : Occ M) (init : Initial d) (jump : Strict e.rank (node d.x))
    (b : e.core.frame.Hist) (free : ∀ k,e.restart.branch k≠b)
    (l : Entry.LeafLub e.core b (node d.x)) (xs : List e.restart.K) :
    ∃z : Track (word xs (stay b free)) e.orgP (idx d) (Sub e.rank) (fun n=>Strict n (node d.x)),
      EndProfile z d := by
  let t := omittedTrack e.sat e.core b (Sub e.rank)
    (fun x hx => cyclic_trace_range e.sat e.w e.cyclic _ (e.core.lift_touch b) hx) d init l
  obtain ⟨u,inu,ui,un⟩ := e.entry_initial d jump.1
  obtain ⟨z,pr⟩ := e.finiteTrack u inu un b free (t.val.reindex ui.symm) xs
  exact ⟨z.reindex ui,pr d jump t.property⟩

end Entry
end Ockhamist.Construction

