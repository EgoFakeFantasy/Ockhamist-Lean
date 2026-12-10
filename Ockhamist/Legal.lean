import Ockhamist.Diagonal

namespace Ockhamist.FO
open Foundation

def Formula.imp {m h} (a b : Formula m h) : Formula m h := .neg (.and a (.neg b))
def Formula.or {m h} (a b : Formula m h) : Formula m h := (Formula.neg a).imp b
def Formula.allT {m h} (p : Formula (m+1) h) : Formula m h := .neg (.someT (.neg p))
def Formula.cmp {m h} (a b : Fin m) : Formula m h := (Formula.eqT a b).or ((Formula.lt a b).or (.lt b a))
def Formula.le {m h} (a b : Fin m) : Formula m h := (Formula.eqT a b).or (.lt a b)
def Formula.iff {m h} (a b : Formula m h) : Formula m h := .and (a.imp b) (b.imp a)

@[simp] theorem eval_imp (P : Raw) {m h} (a b : Formula m h) (t k) :
    P.eval (a.imp b) t k ↔ (P.eval a t k → P.eval b t k) := by
  change (¬(P.eval a t k ∧ ¬P.eval b t k)) ↔ _
  exact ⟨fun h x => Classical.byContradiction (fun no => h ⟨x,no⟩),fun h x => x.2 (h x.1)⟩

@[simp] theorem eval_or (P : Raw) {m h} (a b : Formula m h) (t k) :
    P.eval (a.or b) t k ↔ (P.eval a t k ∨ P.eval b t k) := by
  classical
  unfold Formula.or; rw [eval_imp]
  change (¬ P.eval a t k → P.eval b t k) ↔ _
  exact ⟨fun f => by by_cases a : P.eval a t k; exact Or.inl a; exact Or.inr (f a),
    fun h n => h.resolve_left n⟩

@[simp] theorem eval_allT (P : Raw) {m h} (a : Formula (m+1) h) (t k) :
    P.eval a.allT t k ↔ ∀ x, P.eval a (assign x t) k := by
  change (¬∃x, ¬P.eval a (assign x t) k) ↔ _
  exact ⟨fun h x => Classical.byContradiction (fun n => h ⟨x,n⟩),fun h ⟨x,n⟩ => n (h x)⟩

@[simp] theorem eval_cmp (P : Raw) {m h} (a b : Fin m) (t : Fin m → P.T) (k : Fin h → P.H) :
    P.eval (.cmp a b) t k ↔ (t a=t b ∨ P.lt (t a) (t b) ∨ P.lt (t b) (t a)) := by
  simp [Formula.cmp,Raw.eval]

@[simp] theorem eval_le (P : Raw) {m h} (a b : Fin m) (t : Fin m → P.T) (k : Fin h → P.H) :
    P.eval (.le a b) t k ↔ (t a=t b ∨ P.lt (t a) (t b)) := by simp [Formula.le,Raw.eval]

@[simp] theorem eval_iff (P : Raw) {m h} (a b : Formula m h) (t k) :
    P.eval (a.iff b) t k ↔ (P.eval a t k ↔ P.eval b t k) := by
  change (P.eval (a.imp b) t k ∧ P.eval (b.imp a) t k) ↔ _
  rw [eval_imp,eval_imp]; exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

def Uniform (P : Raw) {m h} (a : Formula m h) := ∀ t k, P.eval a t k

def ir : Formula 1 0 := .neg (.lt 0 0)
def tr : Formula 3 0 := (Formula.lt 0 1).imp ((Formula.lt 1 2).imp (.lt 0 2))
def rootLaw : Formula 2 0 := .someT (.and (.le 0 1) (.le 0 2))
def pastLin : Formula 3 0 := (Formula.lt 0 2).imp ((Formula.lt 1 2).imp (.cmp 0 1))
def chainLaw : Formula 2 1 := (Formula.inc 0 0).imp ((Formula.inc 1 0).imp (.cmp 0 1))
def maxLaw : Formula 1 1 := (Formula.allT ((Formula.inc 0 0).imp (.cmp 1 0))).imp (.inc 0 0)
def coverage : Formula 1 0 := .someH (.inc 0 0)
def extLaw : Formula 0 2 := (Formula.allT ((Formula.inc 0 0).iff (.inc 0 1))).imp (.eqH 0 1)

structure Legal (P : Raw) : Prop where
  ir : Uniform P ir
  tr : Uniform P tr
  root : Uniform P rootLaw
  past : Uniform P pastLin
  chain : Uniform P chainLaw
  max : Uniform P maxLaw
  cover : Uniform P coverage
  ext : Uniform P extLaw

private theorem irS (R : Raw) (t b) : R.eval ir t b ↔ ¬ R.lt (t 0) (t 0) := Iff.rfl
private theorem trS (R : Raw) (t b) : R.eval tr t b ↔ (R.lt (t 0) (t 1) → R.lt (t 1) (t 2) → R.lt (t 0) (t 2)) := by simp [tr,Raw.eval]
private theorem oneAt {X : Type u} (x : X) {n} (t : Fin (n+1) → X) : assign x t (1 : Fin (n+2)) = t 0 := rfl
private theorem twoAt {X : Type u} (x : X) {n} (t : Fin (n+2) → X) : assign x t (2 : Fin (n+3)) = t 1 := rfl
private theorem zeroAt {X : Type u} (x : X) {n} (t : Fin n → X) : assign x t 0 = x := rfl
private theorem rootS (R : Raw) (t b) : R.eval rootLaw t b ↔ ∃ z, (z=t 0 ∨ R.lt z (t 0)) ∧ (z=t 1 ∨ R.lt z (t 1)) := by simp only [rootLaw,Raw.eval,eval_le,zeroAt,oneAt,twoAt]
private theorem pastS (R : Raw) (t b) : R.eval pastLin t b ↔ (R.lt (t 0) (t 2) → R.lt (t 1) (t 2) → t 0=t 1 ∨ R.lt (t 0) (t 1) ∨ R.lt (t 1) (t 0)) := by simp [pastLin,Raw.eval]
private theorem chainS (R : Raw) (t b) : R.eval chainLaw t b ↔ (R.inc (t 0) (b 0) → R.inc (t 1) (b 0) → t 0=t 1 ∨ R.lt (t 0) (t 1) ∨ R.lt (t 1) (t 0)) := by simp [chainLaw,Raw.eval]
private theorem maxS (R : Raw) (t b) : R.eval maxLaw t b ↔ ((∀ y, R.inc y (b 0) → t 0=y ∨ R.lt (t 0) y ∨ R.lt y (t 0)) → R.inc (t 0) (b 0)) := by simp only [maxLaw,eval_imp,eval_allT,eval_cmp,Raw.eval,zeroAt,oneAt]
private theorem covS (R : Raw) (t b) : R.eval coverage t b ↔ ∃ k, R.inc (t 0) k := Iff.rfl
private theorem extS (R : Raw) (t b) : R.eval extLaw t b ↔ ((∀ y, R.inc y (b 0) ↔ R.inc y (b 1)) → b 0=b 1) := by simp [extLaw,Raw.eval,assign]

theorem presentation_legal (P : Presentation) : Legal (underlying P) := by
  exact ⟨fun t k => (irS _ t k).2 (P.tree.irrefl _),
    fun t k => (trS _ t k).2 (@P.tree.trans (t 0) (t 1) (t 2)),
    fun t k => (rootS _ t k).2 (P.tree.commonPast (t 0) (t 1)),
    fun t k => (pastS _ t k).2 (@P.tree.pastLinear (t 0) (t 1) (t 2)),
    fun t k => (chainS _ t k).2 (@P.chain (k 0) (t 0) (t 1)),
    fun t k => (maxS _ t k).2 (P.maximal (k 0) (t 0)),
    fun t k => (covS _ t k).2 (P.cover (t 0)),
    fun t k => (extS _ t k).2 (P.extensional (k 0) (k 1))⟩

def zero {X : Type u} : Fin 0 → X := Fin.elim0
def one {X : Type u} (x : X) : Fin 1 → X := fun _ => x
def two {X : Type u} (x y : X) : Fin 2 → X := assign x (one y)
def three {X : Type u} (x y z : X) : Fin 3 → X := assign x (two y z)

def ofLegal (P : Raw) (L : Legal P) : Presentation where
  tree := {
    Moment := P.T, lt := P.lt,
    irrefl := fun x => (irS P (one x) zero).1 (L.ir _ _),
    trans := fun {x y z} => (trS P (three x y z) zero).1 (L.tr _ _),
    commonPast := fun x y => (rootS P (two x y) zero).1 (L.root _ _),
    pastLinear := fun {x y z} => (pastS P (three x y z) zero).1 (L.past _ _) }
  H := P.H
  val := P.atom
  incidence := P.inc
  chain b := fun {x y} => (chainS P (two x y) (one b)).1 (L.chain _ _)
  maximal b x := (maxS P (one x) (one b)).1 (L.max _ _)
  cover x := (covS P (one x) zero).1 (L.cover _ _)
  extensional b c := (extS P zero (two b c)).1 (L.ext _ _)

theorem transfer_uniform (U : FreeUltra) (P : Nat → Raw.{u,v})
    (dT : ∀ n,(P n).T) (dH : ∀ n,(P n).H) {m h} (f : Formula m h)
    (each : U.large (fun n => Uniform (P n) f)) : Uniform (ultraproduct U P) f := by
  intro t b
  let tt := fun i n => rep (t i) n
  let bb := fun i n => rep (b i) n
  have et : (fun i => pack U (tt i)) = t := funext (fun i => pack_rep (U:=U) (X:=fun n => (P n).T) (t i))
  have eb : (fun i => pack U (bb i)) = b := funext (fun i => pack_rep (U:=U) (X:=fun n => (P n).H) (b i))
  have proof := (los U P dT dH f tt bb).2 (U.up each (fun n un => un _ _))
  exact et ▸ eb ▸ proof

theorem ultra_legal (U : FreeUltra) (P : Nat → Presentation.{u,v})
    (dT : ∀ n,(P n).tree.Moment) (dH : ∀ n,(P n).H) :
    Legal (ultraproduct U (fun n => underlying (P n))) := by
  let tf := fun {m h} (f : Formula m h) (each : ∀ n, Uniform (underlying (P n)) f) =>
    transfer_uniform U (fun n => underlying (P n)) dT dH f (U.up U.top (fun n _ => each n))
  exact ⟨tf _ (fun n => (presentation_legal (P n)).ir),
    tf _ (fun n => (presentation_legal (P n)).tr),tf _ (fun n => (presentation_legal (P n)).root),
    tf _ (fun n => (presentation_legal (P n)).past),tf _ (fun n => (presentation_legal (P n)).chain),
    tf _ (fun n => (presentation_legal (P n)).max),tf _ (fun n => (presentation_legal (P n)).cover),
    tf _ (fun n => (presentation_legal (P n)).ext)⟩

noncomputable def ultraPresentation (U : FreeUltra) (P : Nat → Presentation.{u,v})
    (dT : ∀ n,(P n).tree.Moment) (dH : ∀ n,(P n).H) : Presentation :=
  ofLegal _ (ultra_legal U P dT dH)

end Ockhamist.FO

