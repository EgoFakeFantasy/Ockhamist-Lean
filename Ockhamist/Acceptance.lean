import Ockhamist.Complete

namespace Ockhamist.Native
universe u

/-- Independent literal semantics, on a bare tree and a point valuation.
No designated-history predicate, source model, satisfaction encoding or
syntactic translation occurs here. In well-formed evaluations h contains x. -/
def Actual (T : Tree) (V : Nat → T.Moment → Prop) : Fm → T.Hist → T.Moment → Prop
  | .atom n,_,x => V n x
  | .neg a,h,x => ¬Actual T V a h x
  | .and a b,h,x => Actual T V a h x ∧ Actual T V b h x
  | .box .f a,h,x => ∀y,h.val y → T.lt x y → Actual T V a h y
  | .box .p a,h,x => ∀y,h.val y → T.lt y x → Actual T V a h y
  | .box .c a,_,x => ∀k : T.Hist,k.val x → Actual T V a k x

theorem actual_iff (M : Model) (all : M.Full) (a : Fm) (p : Occ M) :
    Actual M.tree M.val a p.h p.x ↔ Sat a p := by
  induction a generalizing p with
  | atom _ => rfl
  | neg a ih => exact not_congr (ih p)
  | and a b ia ib => exact and_congr (ia p) (ib p)
  | box d a ih =>
    apply Iff.trans _ (holds_boxD p d a.tr).symm
    cases d with
    | f =>
      constructor
      · intro h q pq
        have e : p.h=q.h := pq.1
        exact (ih q).1 (e ▸ h q.x (e ▸ q.through) pq.2)
      · intro h y hy xy
        let q : Occ M := ⟨y,p.h,p.allowed,hy⟩
        exact (ih q).2 (h q ⟨rfl,xy⟩)
    | p =>
      constructor
      · intro h q qp
        have e : p.h=q.h := qp.1.symm
        exact (ih q).1 (e ▸ h q.x (e ▸ q.through) qp.2)
      · intro h y hy yx
        let q : Occ M := ⟨y,p.h,p.allowed,hy⟩
        exact (ih q).2 (h q ⟨rfl,yx⟩)
    | c =>
      constructor
      · intro h q pq; have e : p.x=q.x := pq
        exact (ih q).1 (e ▸ h q.h (e ▸ q.through))
      · intro h k hk
        let q : Occ M := ⟨p.x,k,all k,hk⟩
        exact (ih q).2 (h q rfl)

def allHistories (T : Tree) (V : Nat→T.Moment→Prop) : Model where
  tree := T
  val := V
  allowed _ := True
  covering x := by
    have ch : T.Chain (fun y=>x=y) := fun {_ _} a b=>.inl (a.symm.trans b)
    obtain ⟨h,sub⟩ := Reynolds.full_chain_extension _ ch
    exact ⟨h,trivial,sub x rfl⟩

/-- External acceptance statement: no auxiliary semantic encoding and
no class parameters. Full formula-wise original Reynolds system, for every
bare strict, backwards-linear, common-past tree, point valuation and ACTUAL
maximal history through its evaluation point. -/
theorem original_full_completeness (a : Fm) :
    R a ↔ ∀(T : Tree.{u}) (V : Nat → T.Moment → Prop) (h : T.Hist) (x : T.Moment),
      h.val x → Actual T V a h x := by
  constructor
  · intro proof T V h x hx
    let M := allHistories T V
    let p : Occ M := ⟨x,h,trivial,hx⟩
    exact (actual_iff M (fun _=>trivial) a p).2 (sound proof M (fun _=>trivial) p)
  · intro valid; apply (full_iff a).2
    intro M all p; exact (actual_iff M all a p).1 (valid M.tree M.val p.h p.x p.through)

end Ockhamist.Native
