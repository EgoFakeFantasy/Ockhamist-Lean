import Ockhamist.CutZero

namespace Ockhamist.Construction
open Canonical Temporal
universe u
variable {M : Model.{u}}

theorem weak_core_same (sat : DomainSaturated M) {x y : Occ M}
    (c : ColourEq x.x y.x) (xy : weak .future x y) (yx : weak .future y x) : SameType x y := by
  rcases xy with eq|a; exact eq
  rcases yx with eq|b; exact type_sym eq; exact same_colour_same_core sat c a b

theorem weak_before_on (sat : DomainSaturated M) {u p : Occ M} (le : weak .future u p) :
    ∃ a : Occ M, a.h=p.h ∧ MomentLE (T:=M.tree) a.x p.x ∧ SameType a u := by
  rcases le with same|lt
  · exact ⟨p,rfl,.inl rfl,type_sym same⟩
  · obtain ⟨a,ap,eq⟩ := (exact_image sat .p p (theory u)).1 ((typeRel_future_past sat _ _).1 lt)
    exact ⟨a,ap.1,.inr ap.2,(theory_eq_iff a u).1 eq⟩

private theorem min_before_one (sat : DomainSaturated M) (t a b x y : Occ M)
    (small : ∀ q, idx q=idx t → node q.x=node t.x → weak .future t q)
    (at' : SameType a t) (bt : SameType b t) (before : MomentLE (T:=M.tree) a.x b.x)
    (same : x.sameMoment y) (xh : x.h=a.h) (yh : y.h=b.h)
    (strict : Strict (node x.x) (node a.x)) : SameType x y := by
  have ab : b.h.val a.x := before.elim (fun eq => eq ▸ b.through) (fun l => ancestor_mem b.h l b.through)
  let c : Occ M := ⟨a.x,b.h,b.allowed,ab⟩
  have ci : idx c=idx t := (idx_history (show c.h=b.h from rfl)).trans (type_idx bt)
  have ca : ColourEq c.x t.x := (show ColourEq a.x t.x from type_colour at')
  have cn : node c.x=node t.x := node_colour sat ca
  have ct : weak .future c t := by
    rcases before with eq|lt
    · have cb : c=b := eq_of_occ eq rfl
      exact .inl (cb ▸ bt)
    · exact .inr (flow_of_same (type_refl c) bt (real_flow (show c.later b from ⟨rfl,lt⟩)))
  have sameTC := weak_core_same (x:=t) (y:=c) sat ca.symm (small c ci cn) ct
  have ac : SameType a c := fun f => (at' f).trans (sameTC f)
  have xa : M.tree.lt x.x a.x := time_if_strict sat (xh ▸ x.through) a.through strict
  exact frag_separates sat (frag_common_past (p:=a) (q:=c) (y:=x) (z:=y)
    rfl xh yh same (.inr xa) (Agrees.of_type ac))

/-- LP284.1, derived uniformly in the cyclic and noncyclic cases:
two histories through one moment in the same time-component can diverge
THERE, but have the same complete labels at common earlier-node moments. -/
theorem pre_node_agrees (sat : DomainSaturated M) {p q x y : Occ M} (pq : p.sameMoment q)
    (pi : idx p=idx q) (xy : x.sameMoment y) (xh : x.h=p.h) (yh : y.h=q.h)
    (xp : Strict (node x.x) (node p.x)) : SameType x y := by
  obtain ⟨u,min⟩ := endpoint .future sat p
  let t := u.val
  have ti : idx t=idx p := idx_history u.property.1
  have tn : node t.x=node p.x := u.property.2
  have qn : node q.x=node p.x := congrArg node pq.symm
  have small (r) (ri : idx r=idx t) (rn : node r.x=node t.x) : weak .future t r :=
    min r (ri.trans ti) (rn.trans tn)
  obtain ⟨a,ah,ap,at'⟩ := weak_before_on sat (min p rfl rfl)
  obtain ⟨b,bh,bq,bt⟩ := weak_before_on sat (min q pi.symm qn)
  have yx : node y.x=node x.x := congrArg node xy.symm
  have an := (node_colour sat (type_colour at')).trans tn
  have bn := (node_colour sat (type_colour bt)).trans tn
  have bp : MomentLE (T:=M.tree) b.x p.x := pq ▸ bq
  have compare (z k : M.tree.Moment) (zy : MomentLE (T:=M.tree) z p.x)
      (ky : MomentLE (T:=M.tree) k p.x) : MomentLE (T:=M.tree) z k ∨ MomentLE (T:=M.tree) k z := by
    rcases zy with eq|lt
    · exact .inr (eq ▸ ky)
    rcases ky with eq|kt
    · exact .inl (.inr (eq ▸ lt))
    rcases M.tree.pastLinear lt kt with eq|zk|kz
    · exact .inl (.inl eq)
    · exact .inl (.inr zk)
    · exact .inr (.inr kz)
  rcases compare a.x b.x ap bp with ab|ba
  · exact min_before_one sat t a b x y small at' bt ab xy (xh.trans ah.symm) (yh.trans bh.symm) (an ▸ xp)
  · exact type_sym (min_before_one sat t b a y x small bt at' ba xy.symm (yh.trans bh.symm)
      (xh.trans ah.symm) (by rw [yx,bn]; exact xp))

end Ockhamist.Construction

