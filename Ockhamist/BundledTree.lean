import Ockhamist.Itinerary

namespace Ockhamist.Native.Unfold
open Kamp World

structure Pt (o : World) where
  script : List World
  stamp : Instant
  ok : Legal o script
  onLine : line (active o script) stamp
  trim : cut script stamp=script

@[ext] theorem Pt.ext {o} {p q : Pt o} (sw : p.script=q.script) (st : p.stamp=q.stamp) : p=q := by
  cases p; cases q; cases sw; cases st; rfl

def ptLt {o} (p q : Pt o) := before p.stamp q.stamp ∧ cut q.script p.stamp=p.script
def ptLe {o} (p q : Pt o) := p=q ∨ ptLt p q

theorem lt_trans {o} {p q r : Pt o} (pq : ptLt p q) (qr : ptLt q r) : ptLt p r :=
  ⟨trans pq.1 qr.1,(cut_below pq.1).symm.trans ((congrArg (fun s=>cut s p.stamp) qr.2).trans pq.2)⟩
theorem le_trans {o} {p q r : Pt o} (pq : ptLe p q) (qr : ptLe q r) : ptLe p r := by
  rcases pq with rfl|lt; exact qr
  rcases qr with rfl|lt'; exact .inr lt; exact .inr (lt_trans lt lt')

noncomputable def point {o s} (ok : Legal o s) {t} (on : line (active o s) t) : Pt o :=
  ⟨cut s t,t,(ok.close on).1,(ok.close on).2,cut_idem _ _⟩

theorem point_lt_iff {o s} (ok : Legal o s) {t u : Instant} (inT : line (active o s) t)
    (inU : line (active o s) u) :
    ptLt (point ok inT) (point ok inU) ↔ before t u :=
  ⟨fun h=>h.1,fun h=>⟨h,cut_below h⟩⟩

noncomputable def rootPoint {o : World} {t} (h : line o t) := point (Legal.nil (o:=o)) h

theorem root_above {o} (p : Pt o) : ∃t,∃ on : line o t, ptLe (rootPoint on) p := by
  obtain ⟨t,on,weak,empty⟩ := p.ok.root_before p.onLine (fun w h=>(mem_cut.1 (p.trim ▸ h)).2)
  refine ⟨t,on,?_⟩
  rcases weak with e|lt
  · exact .inl (Pt.ext (by rw [e,p.trim] at empty; exact empty.symm) e)
  · exact .inr ⟨lt,empty⟩

noncomputable def tree (o : World) : Tree where
  Moment := Pt o
  lt := ptLt
  irrefl := fun p h=>ir _ h.1
  trans := lt_trans
  commonPast := by
    intro p q
    obtain ⟨t,on,lp⟩ := root_above p
    obtain ⟨u,un,lq⟩ := root_above q
    rcases total on un with e|tu|ut
    · cases e; exact ⟨_,lp,lq⟩
    · exact ⟨rootPoint on,lp,le_trans (.inr ((point_lt_iff .nil on un).2 tu)) lq⟩
    · exact ⟨rootPoint un,le_trans (.inr ((point_lt_iff .nil un on).2 ut)) lp,lq⟩
  pastLinear := by
    intro p q r pr qr
    rcases past_linear pr.1 qr.1 with e|pq|qp
    · exact .inl (Pt.ext (pr.2.symm.trans ((congrArg (cut r.script) e).trans qr.2)) e)
    · exact .inr (.inl ⟨pq,(congrArg (fun s=>cut s p.stamp) qr.2).symm.trans ((cut_below pq).trans pr.2)⟩)
    · exact .inr (.inr ⟨qp,(congrArg (fun s=>cut s q.stamp) pr.2).symm.trans ((cut_below qp).trans qr.2)⟩)

def incidence {o} (p : Pt o) (s : List World) := line (active o s) p.stamp ∧ cut s p.stamp=p.script
abbrev Branch (o : World) := {s // Legal o s}

theorem point_through {o s} (b : Legal o s) {t} (h : line (active o s) t) :
    incidence (point b h) s := ⟨h,rfl⟩

theorem point_rep {o s} (ok : Legal o s) {p : Pt o} (h : incidence p s) : point ok h.1=p :=
  Pt.ext h.2 rfl

theorem path_chain {o} (b : Branch o) : (tree o).Chain (fun p=>incidence p b.val) := by
  intro p q hp hq
  rw [←point_rep b.property hp,←point_rep b.property hq]
  rcases total hp.1 hq.1 with e|pq|qp
  · exact .inl (Pt.ext (congrArg (cut b.val) e) e)
  · exact .inr (.inl ((point_lt_iff _ _ _).2 pq))
  · exact .inr (.inr ((point_lt_iff _ _ _).2 qp))

theorem path_down {o} {s : List World} {p q : Pt o} (h : incidence q s) (pq : ptLt p q) :
    incidence p s := ⟨down h.1 pq.1,(cut_below pq.1).symm.trans
      ((congrArg (fun w=>cut w p.stamp) h.2).trans pq.2)⟩

theorem path_maximal {o} (b : Branch o) (p : Pt o)
    (com : ∀q,incidence q b.val → p=q ∨ ptLt p q ∨ ptLt q p) : incidence p b.val := by
  classical
  apply Classical.byContradiction; intro no
  have after (t : Instant) (on : line (active o b.val) t) : ptLt (point b.property on) p := by
    have h := point_through b.property on
    rcases com _ h with e|lt|gt
    · exact (no (e ▸ h)).elim
    · exact (no (path_down h lt)).elim
    · exact gt
  obtain ⟨t,on,all⟩ := b.property.visible
  have eq : cut p.script t=b.val := (after t on).2.trans all
  rcases p.ok.first_missing t with full|⟨w,win,wout,_,u,un,wu⟩
  · have ps : p.script=b.val := full.trans eq
    exact no (ps ▸ (show incidence p p.script from ⟨p.onLine,p.trim⟩))
  · rw [eq] at un wout
    have cp : cut p.script u = cut b.val u := (after u un).2
    have emb : w∈cut b.val u := cp ▸ (mem_cut.2 ⟨win,wu⟩ : w∈cut p.script u)
    exact wout (mem_cut.1 emb).1

theorem path_ext {o} (b c : Branch o) (eq : ∀p : Pt o,incidence p b.val ↔ incidence p c.val) : b=c := by
  obtain ⟨t,bt,visB⟩ := b.property.visible
  obtain ⟨u,cu,visC⟩ := c.property.visible
  let p := point b.property bt
  let q := point c.property cu
  have pc : incidence p c.val := (eq p).1 (point_through _ _)
  have qb : incidence q b.val := (eq q).2 (point_through _ _)
  have get {a z : Branch o} {t u} (atT : cut a.val t=a.val)
      (sameT : cut z.val u=cut a.val u) (le : weak t u) (visZ : cut z.val u=z.val) : a=z := by
    apply Subtype.ext
    have h : cut a.val u=a.val := cut_all (by
      intro w hw
      have wt := (mem_cut.1 (atT ▸ hw)).2
      rcases le with e|tu; exact e ▸ wt; exact trans wt tu)
    exact h.symm.trans (sameT.symm.trans visZ)
  rcases total bt qb.1 with e|tu|ut
  · exact get visB qb.2.symm (.inl e) visC
  · exact get visB qb.2.symm (.inr tu) visC
  · exact (get visC pc.2.symm (.inr ut) visB).symm

noncomputable def presentation (o : World) : FO.Presentation where
  tree := tree o
  H := Branch o
  val n p := ∃x,time x=p.stamp ∧ x.mem (.atom n)
  incidence := fun p b=>incidence p b.val
  chain := path_chain
  maximal := path_maximal
  cover := fun p=>⟨⟨p.script,p.ok⟩,p.onLine,p.trim⟩
  extensional := path_ext

end Ockhamist.Native.Unfold
