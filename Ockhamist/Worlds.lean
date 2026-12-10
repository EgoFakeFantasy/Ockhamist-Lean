import Ockhamist.Names

namespace Ockhamist.Native

structure Permit where
  yes : Fm → Prop
  down : ∀{a b},yes a → Ent a b → yes b
  safe : ∀{a},yes a → Cons a
  split : ∀{a},yes a → ∀b,yes (a.and b) ∨ yes (a.and b.neg)
  tag : ∀(a : Fm) (r : Req),yes (a.and r.form) → ∃n,yes (a.and (r.tagged n))

def startingPermit : Permit where
  yes := Cons
  down := cons_of_ent
  safe := id
  split := by
    intro a ca b; apply Classical.or_iff_not_imp_left.2; intro n y
    have x : B ((a.and b).neg) := Classical.byContradiction n
    exact ca (lift2 x y (by intro v; simp; grind))
  tag := fun a r=>r.name_under a

/-- Canonical point with every finite, guarded existential path request
named locally at its own endpoint. No consistency test for infinite rules. -/
structure World where
  mem : Fm → Prop
  mono : ∀{a b},Ent a b → mem a → mem b
  prov : ∀{a}, B a → mem a
  pair : ∀a b,mem (a.and b) ↔ mem a ∧ mem b
  neg : ∀a,mem a.neg ↔ ¬mem a
  named : ∀r : Req,mem r.form → ∃n,mem (r.tagged n)

@[ext] theorem World.ext {x y : World} (h : ∀a,x.mem a ↔ y.mem a) : x=y := by
  cases x; cases y; congr; exact funext (fun a=>propext (h a))

namespace Permit
private theorem advance (P : Permit) {a} (yes : P.yes a) (r : Req) :
    ∃s : {s // P.yes s}, Ent s.val a ∧
      ((∃n,Ent s.val (r.tagged n)) ∨ Ent s.val r.form.neg) := by
  classical
  by_cases can : P.yes (a.and r.form)
  · obtain ⟨n,h⟩ := P.tag a r can
    exact ⟨⟨_,h⟩,ent_bool (fun _ h=>h.1),Or.inl ⟨n,ent_bool (fun _ h=>h.2)⟩⟩
  · have h := (P.split yes r.form).resolve_left can
    exact ⟨⟨_,h⟩,ent_bool (fun _ h=>h.1),Or.inr (ent_bool (fun _ h=>h.2))⟩

private noncomputable def stage (P : Permit) (seed : {a // P.yes a}) : Nat → {a // P.yes a}
  | 0 => seed
  | n+1 => (P.advance (stage P seed n).property (Req.atNat n)).choose

private theorem step_spec (P : Permit) (seed : {a // P.yes a}) (n : Nat) :
    Ent (P.stage seed (n+1)).val (P.stage seed n).val ∧
    ((∃k,Ent (P.stage seed (n+1)).val ((Req.atNat n).tagged k)) ∨
       Ent (P.stage seed (n+1)).val (Req.atNat n).form.neg) :=
  (P.advance (P.stage seed n).property (Req.atNat n)).choose_spec

private theorem desc (P : Permit) (s : {a // P.yes a}) {i j} (ij : i≤j) :
    Ent (P.stage s j).val (P.stage s i).val := by
  induction ij with
  | refl => exact ent_refl _
  | step _ ih => exact ent_trans (P.step_spec s _).1 ih

/-- An actual maximally decidable Boolean theory, closed under the native
Hilbert calculus and all guarded name requests, entirely inside a prescribed
downward closed permission predicate. -/
theorem produce (P : Permit) {a : Fm} (seed : P.yes a) :
    ∃x : World,x.mem a ∧ ∀{b},x.mem b → P.yes b := by
  classical
  let s : {a // P.yes a} := ⟨a,seed⟩
  let mem (b : Fm) := ∃n, Ent (P.stage s n).val b
  have mono {b c} (bc : Ent b c) (h : mem b) : mem c := by
    obtain ⟨n,nb⟩ := h; exact ⟨n,ent_trans nb bc⟩
  have prov {b} (h : B b) : mem b :=
    ⟨0,lift1 h (by intro v; simp; grind)⟩
  have pair (b c : Fm) : mem (b.and c) ↔ mem b ∧ mem c := by
    constructor
    · intro h; exact ⟨mono (ent_bool (a:=b.and c) (fun _ h=>h.1)) h,mono (ent_bool (a:=b.and c) (fun _ h=>h.2)) h⟩
    · rintro ⟨⟨n,nb⟩,⟨m,mc⟩⟩
      exact ⟨max n m,ent_both (ent_trans (P.desc s (Nat.le_max_left _ _)) nb)
                             (ent_trans (P.desc s (Nat.le_max_right _ _)) mc)⟩
  have no (b : Fm) (p : mem b) (q : mem b.neg) : False := by
    obtain ⟨n,h⟩ := (pair _ _).2 ⟨p,q⟩
    exact (P.safe (P.stage s n).property) (lift1 h (by intro v; simp))
  have decide (r : Req) : (∃k,mem (r.tagged k)) ∨ mem r.form.neg := by
    obtain ⟨n,hn⟩ := Req.atNat_onto r
    have e := (P.step_spec s n).2
    rw [hn] at e
    exact e.elim (fun ⟨k,h⟩=>Or.inl ⟨k,n+1,h⟩) (fun h=>Or.inr ⟨n+1,h⟩)
  have neg (b : Fm) : mem b.neg ↔ ¬mem b := by
    refine ⟨fun q p=>no b p q,?_⟩
    intro bad
    rcases decide (.stop b) with ⟨k,h⟩|h
    · exact (bad (mono ((Req.stop b).erase_tag k) h)).elim
    · exact h
  have named (r : Req) (h : mem r.form) : ∃k,mem (r.tagged k) :=
    (decide r).resolve_right (fun q=>no _ h q)
  refine ⟨⟨mem,mono,prov,pair,neg,named⟩,⟨0,ent_refl a⟩,?_⟩
  rintro b ⟨n,h⟩
  exact P.down (P.stage s n).property h

end Permit

theorem canonical_start {a : Fm} (yes : Cons a) : ∃x : World,x.mem a := by
  obtain ⟨x,h,_⟩ := startingPermit.produce yes
  exact ⟨x,h⟩

end Ockhamist.Native
