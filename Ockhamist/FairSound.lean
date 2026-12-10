import Ockhamist.Representation

namespace Ockhamist.Foundation
universe u
variable {α : Type u}

def UnionFamily (V : Pred α → Prop) : Pred α := fun x => ∃s,V s ∧ s x
def Nested (V : Pred α → Prop) := ∀s t,V s → V t → Inc s t ∨ Inc t s

/-- Explicit set form of the maximal principle for a nonempty family
closed under unions of NONEMPTY nested subfamilies. -/
theorem maximalSet (P : Pred α → Prop) (start : ∃s,P s)
    (union : ∀V,(∃s,V s) → (∀s,V s → P s) → Nested V → P (UnionFamily V)) :
    ∃s,P s ∧ ∀t,P t → Inc s t → Inc t s := by
  classical
  let S := {s : Pred α // P s}
  let lt (s t : S) := Inc s.val t.val ∧ ¬Inc t.val s.val
  obtain ⟨s,max⟩ := maximal_principle lt (fun _ h => h.2 h.1)
    (fun {_ _ _} f g => ⟨fun x hx => g.1 x (f.1 x hx),fun h => f.2 (fun x hx => h x (g.1 x hx))⟩) (by
      intro C lin
      by_cases ne : ∃s,C s
      · let V (a : Pred α) := ∃b : S,C b ∧ b.val=a
        have vp : ∀a,V a→P a := fun _ ⟨b,_,eq⟩ => eq ▸ b.property
        have ln : Nested V := by
          rintro a b ⟨v,cv,rfl⟩ ⟨w,cw,rfl⟩
          rcases lin v w cv cw with rfl|h|h
          · exact .inl (fun _ a => a)
          · exact .inl h.1
          · exact .inr h.1
        obtain ⟨a,ca⟩ := ne
        let z : S := ⟨UnionFamily V,union V ⟨a.val,a,ca,rfl⟩ vp ln⟩
        refine ⟨z,fun y cy => ?_⟩
        have yz : Inc y.val z.val := fun x hx => ⟨y.val,⟨y,cy,rfl⟩,hx⟩
        by_cases zy : Inc z.val y.val
        · exact .inl (Subtype.ext (funext (fun x => propext ⟨yz x,zy x⟩)))
        · exact .inr ⟨yz,zy⟩
      · obtain ⟨a,sa⟩ := start
        exact ⟨⟨a,sa⟩,fun y cy => (ne ⟨y,cy⟩).elim⟩)
  exact ⟨s.val,s.property,fun t h inc => Classical.byContradiction (fun n => max ⟨t,h⟩ ⟨inc,n⟩)⟩

end Ockhamist.Foundation

namespace Ockhamist.Reynolds
open Foundation
universe u
variable {T : Tree.{u}}

theorem chain_union {V : (T.Moment → Prop) → Prop} (chain : ∀s,V s→ T.Chain s) (nested : Nested V) :
    T.Chain (UnionFamily V) := by
  rintro x y ⟨s,vs,sx⟩ ⟨t,vt,ty⟩
  exact (nested s t vs vt).elim (fun st => chain t vt (st _ sx) ty) (fun ts => chain s vs sx (ts _ ty))

theorem full_chain_extension (C : T.Moment → Prop) (ch : T.Chain C) :
    ∃ h : T.Hist, Inc C h.val := by
  let P (s : T.Moment → Prop) := T.Chain s ∧ Inc C s
  obtain ⟨s,⟨cs,ins⟩,max⟩ := maximalSet P ⟨C,ch,fun _ h=>h⟩ (by
    rintro V ⟨v,vv⟩ all ns
    exact ⟨chain_union (fun s hs => (all s hs).1) ns,fun x hx => ⟨v,vv,(all v vv).2 x hx⟩⟩)
  exact ⟨⟨s,cs,fun k ck sk => max k ⟨ck,fun x hx => sk x (ins x hx)⟩ sk⟩,ins⟩

def Fair (root : T.Moment) {n : Nat} (L : Fin n → T.Moment → Prop) (C : T.Moment → Prop) :=
  T.Chain C ∧ (∀x,C x → root=x ∨ T.lt root x) ∧
  ∀x,C x→∀i,∃y,C y ∧ T.lt x y ∧ L i y

theorem fair_max (root : T.Moment) {n : Nat} (L : Fin n → T.Moment → Prop) :
    ∃C,Fair root L C ∧ ∀D,Fair root L D → Inc C D → Inc D C := by
  apply maximalSet
  · exact ⟨fun _=>False,fun {_ _} f=>f.elim,fun _ f=>f.elim,fun _ f=>f.elim⟩
  · intro V _ all nv
    refine ⟨chain_union (fun s hs => (all s hs).1) nv,?_,?_⟩
    · rintro x ⟨s,vs,sx⟩; exact (all s vs).2.1 _ sx
    · rintro x ⟨s,vs,sx⟩ i; obtain ⟨y,sy,xy,li⟩ := (all s vs).2.2 _ sx i
      exact ⟨y,⟨s,vs,sy⟩,xy,li⟩

theorem nat_chain_lt {F : Nat → T.Moment} (step : ∀n,T.lt (F n) (F (n+1))) {a b : Nat}
    (ab : a<b) : T.lt (F a) (F b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases eq : a=b
    · subst a; exact step b
    · exact T.trans (ih (by omega)) (step b)

/-- Starting at any realizable label one can progress a strictly ascending
omega-chain, visiting EVERY label cofinally. No assertion that the chain
is cofinal in a preselected maximal history. -/
theorem cycle_run (c : Cycle) (L : Fin c.size → T.Moment → Prop) (root : T.Moment)
    (next : ∀ x, (root=x ∨ T.lt root x) → ∀i,L i x → ∃y,T.lt x y ∧ L (c.stepIx i 1) y)
    (x : T.Moment) (rx : root=x ∨ T.lt root x) (i : Fin c.size) (ix : L i x) :
    ∃f : Nat → T.Moment,f 0=x ∧ (∀n,T.lt (f n) (f (n+1))) ∧
      ∀n j,∃m,n<m ∧ L j (f m) := by
  classical
  let S := {p : T.Moment × Fin c.size // (root=p.1 ∨ T.lt root p.1) ∧ L p.2 p.1}
  let adv (p : S) := next p.val.1 p.property.1 p.val.2 p.property.2
  let step (p : S) : S := ⟨⟨(adv p).choose,c.stepIx p.val.2 1⟩,
    .inr (p.property.1.elim (fun eq => (Iff.of_eq (congrArg (fun v=>T.lt v (adv p).choose) eq)).2 (adv p).choose_spec.1) (fun low => T.trans low (adv p).choose_spec.1)),
    (adv p).choose_spec.2⟩
  let run (n : Nat) := Nat.rec (motive:=fun _ => S) ⟨⟨x,i⟩,rx,ix⟩ (fun _ v => step v) n
  have walk (n k : Nat) : (run (n+k)).val.2=c.stepIx (run n).val.2 k := by
    induction k with
    | zero => exact (stepIx_zero _ _).symm
    | succ k ih => exact (congrArg (fun j=>c.stepIx j 1) ih).trans (stepIx_succ _ _ _)
  refine ⟨fun n => (run n).val.1,rfl,fun n=>(adv (run n)).choose_spec.1,?_⟩
  intro n j; obtain ⟨k,yes⟩ := cycle_positive_hit c (run n).val.2 j
  exact ⟨n+(k+1),by omega,((walk n (k+1)).trans yes) ▸ (run (n+(k+1))).property.2⟩

end Ockhamist.Reynolds

