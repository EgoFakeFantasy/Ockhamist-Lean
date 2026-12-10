import Ockhamist.Tour

namespace Ockhamist.Construction
open Canonical Temporal Address Foundation
universe u v
variable {M : Model.{u}} {R : Rules.{v}} {B : Blocks R}

namespace SpineIndex
abbrev J (t : Terminal B) := Option {e : R.E // t.address.val e}

def address (t : Terminal B) : J t → Addr R
  | none => t.address
  | some e => cut t.address e.val

def next (t : Terminal B) (e : {e : R.E // t.address.val e}) :
    Next (address t (.some e)) t.address e.val := ⟨e.property,rfl⟩

def localHist (t : Terminal B) : (j : J t) → (B.frame (address t j)).Hist
  | none => t.hist
  | some e => B.exit _ e.val (next t e).legal

def rel (t : Terminal B) : J t → J t → Prop
  | some e,some f => R.lt e.val f.val
  | some _,none => True
  | _,_ => False

theorem compare (t : Terminal B) (j k : J t) : j=k ∨ rel t j k ∨ rel t k j := by
  cases j <;> cases k
  · exact .inl rfl
  · exact .inr (.inr trivial)
  · exact .inr (.inl trivial)
  case some.some e f =>
    rcases t.address.property.lin _ _ e.property f.property with eq|lt|gt
    · exact .inl (congrArg some (Subtype.ext eq))
    · exact .inr (.inl lt)
    · exact .inr (.inr gt)

theorem addr_inj (t : Terminal B) {j k : J t} (eq : address t j=address t k) : j=k := by
  cases j <;> cases k
  · rfl
  case none.some f => exact ((next t f).proper eq.symm).elim
  case some.none e => exact ((next t e).proper eq).elim
  case some.some e f =>
    have n : Next (address t (.some e)) t.address f.val := eq ▸ next t f
    exact congrArg some (Subtype.ext ((next t e).unique n))

def insert (t : Terminal B) (j : J t) (x : Line (localHist t j)) : Line (trace t) :=
  ⟨.pt (address t j) x.val,by cases j with
                            | none => exact InTrace.final x.property
                            | some e => exact InTrace.prior (next t e) x.property⟩

theorem inj (t : Terminal B) (j k : J t) (x : Line (localHist t j)) (y : Line (localHist t k))
    (eq : insert t j x=insert t k y) :
    (⟨j,x⟩: Sigma (fun l => Line (localHist t l)))=⟨k,y⟩ := by
  have coord := congrArg Subtype.val eq
  have jk := addr_inj t (show address t j=address t k from congrArg Pt.addr coord)
  subst k
  have xy : x.val=y.val := by injection coord
  exact congrArg (Sigma.mk j) (Subtype.ext xy)

theorem onto (t : Terminal B) (x : Line (trace t)) :
    ∃ p : Sigma (fun l => Line (localHist t l)), insert t p.1 p.2=x := by
  obtain ⟨p,hp⟩ := x; cases hp with
  | final a => exact ⟨⟨none,⟨_,a⟩⟩,rfl⟩
  | prior n a =>
    let e := (⟨_,n.mem⟩ : {e : R.E // t.address.val e})
    have eq := n.cut_eq
    cases eq
    exact ⟨⟨some e,⟨_,a⟩⟩,rfl⟩

theorem within (t : Terminal B) (j : J t) (x y : Line (localHist t j)) :
    B.tree.lt (insert t j x).val (insert t j y).val ↔ (B.frame (address t j)).lt x.val y.val := by
  refine ⟨?_,fun p => .loc p⟩
  intro p; cases p with | loc p => exact p | hop n _ => exact (n.proper rfl).elim

theorem across (t : Terminal B) (j k : J t) (jk : rel t j k)
    (x : Line (localHist t j)) (y : Line (localHist t k)) :
    B.tree.lt (insert t j x).val (insert t k y).val := by
  cases j with
  | none => cases k <;> exact False.elim jk
  | some e => cases k with
    | none => exact .hop (next t e) x.property
    | some f => exact .hop ((next t e).middle (cut_prefix t.address f.val) ⟨e.property,jk⟩) x.property

end SpineIndex

theorem root_under_receive (sat : DomainSaturated M) {W : Macro.{u,v} M} (N : CyclicNode M)
    (C : Addr (rules W N)) : Sub N.val (receive N C.val).val := by
  classical
  by_cases run : ∃e,C.val e
  · obtain ⟨f,cf,first⟩ := C.property.min C.val (fun _ c => c) run
    have emp : (cut C f).val=(fun _ => False) :=
      funext (fun e => propext ⟨fun h => first e h.1 h.2,False.elim⟩)
    have src : f.src=receive N (cut C f).val := C.property.ok f cf
    have sr : f.src=N := src.trans ((congrArg (receive (W:=W) N) emp).trans (receive_root N))
    have up := (above_all sat N C.property.lin f cf).1
    change Sub f.src.val (receive N C.val).val at up
    rw [sr] at up; exact up
  · have emp : C.val=(fun _ => False) := funext (fun e => propext ⟨fun h => run ⟨e,h⟩,False.elim⟩)
    have eq : receive N C.val = N := ((congrArg (receive (W:=W) N) emp).trans (receive_root N))
    rw [eq]; exact le_refl _

theorem rank_comparable (sat : DomainSaturated M) {p q : Occ M} (same : idx p=idx q) :
    Sub (node p.x) (node q.x) ∨ Sub (node q.x) (node p.x) := by
  obtain ⟨r,qh,rp⟩ := idx_image sat same (show p.h=p.h from rfl)
  have rr := node_colour sat (type_colour rp)
  have cmp := q.h.property.1 (show q.h.val r.x from qh.symm ▸ r.through) q.through
  rcases cmp with re|before|after
  · exact .inl (rr ▸ (show Sub (node r.x) (node q.x) from re ▸ le_refl _))
  · exact .inl (rr ▸ time_sub sat before)
  · exact .inr (rr ▸ time_sub sat after)

end Ockhamist.Construction

