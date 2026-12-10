import Ockhamist.BundledTree

namespace Ockhamist.Native.Unfold
open Kamp World
universe u v

theorem up_ext {A : Type v} {x y : ULift.{u} A} (eq : x.down=y.down) : x=y := by cases x; cases y; cases eq; rfl

/-- Lift just the point sort so the same genuinely small base construction
can meet each universe-polymorphic full-validity statement. -/
noncomputable def pres (o : World) : FO.Presentation.{u,0} where
  tree := {
    Moment := ULift.{u} (Pt o)
    lt := fun p q=>ptLt p.down q.down
    irrefl := fun x=>(tree o).irrefl x.down
    trans := lt_trans
    commonPast := fun p q=>by obtain ⟨z,l,r⟩ := (tree o).commonPast p.down q.down
                              exact ⟨.up z,l.imp_left (fun e=>up_ext e),r.imp_left (fun e=>up_ext e)⟩
    pastLinear := fun a b=>(Tree.pastLinear (tree o) a b).imp_left (fun e=>up_ext e)
  }
  H := Branch o
  val n p := ∃x,time x=p.down.stamp ∧ x.mem (.atom n)
  incidence := fun p b=>incidence p.down b.val
  chain := fun b _ _ h k=>(path_chain b h k).imp_left (fun e=>up_ext e)
  maximal := fun b x h=>path_maximal b x.down (fun q hq=>(h (.up q) hq).imp_left (congrArg ULift.down))
  cover := fun p=>⟨⟨p.down.script,p.down.ok⟩,p.down.onLine,p.down.trim⟩
  extensional := fun b c h=>path_ext b c (fun x=>h (.up x))

structure Coord (o : World) where
  b : Branch o
  w : World
  sameCol : col (active o b.val) w

namespace Coord
variable {o : World}
theorem onLine (p : Coord o) : line (active o p.b.val) (time p.w) := ⟨p.w,p.sameCol,rfl⟩
noncomputable def physical (p : Coord o) := point p.b.property p.onLine
noncomputable def occ (p : Coord o) : Occ (pres.{u} o).model :=
  (pres o).occ (.up p.physical) p.b (point_through p.b.property p.onLine)

theorem onto (q : Occ (pres.{u} o).model) : ∃p : Coord o,p.occ=q := by
  obtain ⟨b,h,eq⟩ := (pres o).onto_occ q
  change incidence q.x.down b.val at h
  obtain ⟨w,c,tw⟩ := h.1
  let p : Coord o := ⟨b,w,c⟩
  have st : p.physical=q.x.down := Pt.ext ((congrArg (cut b.val) tw).trans h.2) tw
  exact ⟨p,(eq_of_occ (p:=p.occ) (q:=(pres o).occ q.x b h) (up_ext st) rfl).trans eq⟩

theorem later {p q : Coord o} (pq : p.occ.{u}.later q.occ) : lt p.w q.w := by
  have hb : p.b=q.b := (pres o).history_inj pq.1
  have c : col p.w q.w := col_trans (col_symm p.sameCol) (hb ▸ q.sameCol)
  exact reflect c pq.2.1

theorem forth (p q : Coord o) (d : Domain) (pq : d.reach p.occ.{u} q.occ) : rel d p.w q.w := by
  cases d with
  | f => exact later pq
  | p => exact converse .f (later pq)
  | c => exact same.1 (congrArg (fun x : ULift.{u} (Pt o)=>x.down.stamp) pq)

def stay (p : Coord o) {w : World} (c : col p.w w) : Coord o := ⟨p.b,w,col_trans p.sameCol c⟩

theorem future (p : Coord o) (z : World) (h : lt p.w z) :
    ∃q : Coord o, p.occ.{u}.later q.occ ∧ q.w=z := by
  let q : Coord o := ⟨p.b,z,col_trans p.sameCol (Or.inr (Or.inl h))⟩
  exact ⟨q,⟨rfl,(point_lt_iff p.b.property p.onLine q.onLine).2 (earlier h)⟩,rfl⟩
theorem past (p : Coord o) (z : World) (h : lt z p.w) :
    ∃q : Coord o, q.occ.{u}.later p.occ ∧ q.w=z := by
  let q : Coord o := ⟨p.b,z,col_trans p.sameCol (Or.inr (Or.inr h))⟩
  exact ⟨q,⟨rfl,(point_lt_iff p.b.property q.onLine p.onLine).2 (earlier h)⟩,rfl⟩

/-- A historical alternative at the SAME physical point; at a terminal
instant the original MB/HN axioms imply that the two canonical labels already
coincide. At a live instant append a fresh actual-history code. -/
theorem alternative (p : Coord o) (w : World) (eq : eqv p.w w) :
    ∃q : Coord o,p.occ.{u}.sameMoment q.occ ∧ q.w=w := by
  classical
  by_cases live : ∃z,lt w z
  · let z := p.physical
    have tw : time w=z.stamp := (same.2 eq).symm
    have anc : line (active o z.script) (time w) := tw ▸ z.onLine
    have above : ∀a,a∈z.script→before (time a) (time w) := by
      intro a mem; rw [tw]; exact (mem_cut.1 (z.trim ▸ mem)).2
    let b : Branch o := ⟨w::z.script,.add z.ok w anc above live⟩
    let q : Coord o := ⟨b,w,col_refl w⟩
    have ids : q.physical.script=z.script := by
      change cut (w::z.script) (time w)=z.script
      rw [cut_no _ (ir _),tw,z.trim]
    have e : q.physical=p.physical := Pt.ext ids tw
    exact ⟨q,congrArg ULift.up e.symm,rfl⟩
  · exact ⟨p,rfl,(terminal_eq (c_symm eq) (fun z h=>live ⟨z,h⟩)).symm⟩

theorem back (p : Coord o) (d : Domain) (w : World) (yes : rel d p.w w) :
    ∃q : Coord o,d.reach p.occ.{u} q.occ ∧ q.w=w := by
  cases d with
  | f => exact p.future w yes
  | p => exact p.past w (converse .p yes)
  | c => exact p.alternative w yes

theorem truth (a : Fm) (p : Coord o) : Sat a p.occ.{u} ↔ p.w.mem a := by
  induction a generalizing p with
  | atom n =>
    exact ⟨fun ⟨x,eq,h⟩=>(atom_agree (same.1 eq) n).1 h,fun h=>⟨p.w,rfl,h⟩⟩
  | neg a ih => exact (not_congr (ih p)).trans (p.w.neg a).symm
  | and a b ia ib => exact (and_congr (ia p) (ib p)).trans (p.w.pair a b).symm
  | box d a ih =>
    apply (holds_boxD _ _ _).trans _
    rw [p.w.box_iff]
    constructor
    · intro sem w reach
      obtain ⟨q,pq,eq⟩ := p.back d w reach
      exact eq ▸ (ih q).1 (sem q.occ pq)
    · intro syn r pr
      obtain ⟨q,rfl⟩ := onto r
      exact (ih q).2 (syn q.w (p.forth q d pr))

end Coord
end Ockhamist.Native.Unfold

namespace Ockhamist.Native
open Unfold
universe u

/-- Reynolds 2003, §4, Lemma 1, the original B bundled completeness.
Constructive witness statement (metatheory may use classical choice). -/
theorem bundled_complete : BundledComplete.{u} := by
  intro a consistent
  obtain ⟨w,m⟩ := canonical_start consistent
  let p : Coord w := ⟨⟨[],.nil⟩,w,World.col_refl w⟩
  exact ⟨(pres w).model,p.occ,(p.truth a).2 m⟩

/-- Original printed G/H/□ Hilbert calculus: precisely the formulas valid
on all actual maximal histories of all Ockhamist trees. No input theorems,
witnesses, oracle, or assumed completeness/realization interface. -/
theorem full_iff (a : Fm) : R a ↔ FullValid.{u} a.tr :=
  full_iff_of_bundled bundled_complete a

end Ockhamist.Native
