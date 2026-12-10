import Ockhamist.FreeFilter
import Ockhamist.FiniteSource

namespace Ockhamist.FO
open Foundation
set_option linter.checkUnivs false
universe u v

/-- Raw two-sorted structures make Łoś available BEFORE legality of the
ultraproduct bundle has been established. -/
structure Raw where
  T : Type u
  H : Type v
  lt : T → T → Prop
  inc : T → H → Prop
  atom : Nat → T → Prop

def underlying (P : Presentation) : Raw := ⟨P.tree.Moment,P.H,P.tree.lt,P.incidence,P.val⟩

def Raw.eval (P : Raw) : {m h : Nat} → Formula m h →
    (Fin m → P.T) → (Fin h → P.H) → Prop
  | _,_,.lt i j, t,_ => P.lt (t i) (t j)
  | _,_,.eqT i j,t,_ => t i = t j
  | _,_,.eqH i j,_,b => b i = b j
  | _,_,.inc i j,t,b => P.inc (t i) (b j)
  | _,_,.atom n i,t,_ => P.atom n (t i)
  | _,_,.bot,_,_ => False
  | _,_,.neg f,t,b => ¬ P.eval f t b
  | _,_,.and f g,t,b => P.eval f t b ∧ P.eval g t b
  | _,_,.someT f,t,b => ∃ x, P.eval f (assign x t) b
  | _,_,.someH f,t,b => ∃ h, P.eval f t (assign h b)

theorem underlying_eval {P : Presentation} {m h} (f : Formula m h) (t b) :
    (underlying P).eval f t b ↔ Realize P f t b := by
  induction f with
  | lt | eqT | eqH | inc | atom | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih _ _)
  | and _ _ ih jh => exact and_congr (ih _ _) (jh _ _)
  | someT _ ih => exact exists_congr (fun x => ih _ _)
  | someH _ ih => exact exists_congr (fun x => ih _ _)

def aeSetoid (U : FreeUltra) (X : Nat → Type u) : Setoid (∀ n, X n) where
  r a b := U.large (fun n => a n = b n)
  iseqv := ⟨fun _ => U.up U.top (fun _ _ => rfl),
    fun e => U.up e (fun _ h => h.symm),
    fun x y => U.up (U.inter x y) (fun _ h => h.1.trans h.2)⟩

def Ultra (U : FreeUltra) (X : Nat → Type u) := Quotient (aeSetoid U X)
def pack (U : FreeUltra) {X : Nat → Type u} (f : ∀ n, X n) : Ultra U X := Quotient.mk _ f
noncomputable def rep {U : FreeUltra} {X : Nat → Type u} (x : Ultra U X) : ∀ n, X n := (Quotient.exists_rep x).choose
theorem pack_rep {U : FreeUltra} {X : Nat → Type u} (x : Ultra U X) : pack U (rep x) = x := (Quotient.exists_rep x).choose_spec

theorem eq_ae {U : FreeUltra} {X : Nat → Type u} (f g : ∀ n, X n) :
    pack U f = pack U g ↔ U.large (fun n => f n = g n) := ⟨Quotient.exact,fun h => @Quotient.sound _ (aeSetoid U X) f g h⟩

theorem ae_rep_pack (U : FreeUltra) {X : Nat → Type u} (f : ∀ n, X n) :
    U.large (fun n => rep (pack U f) n = f n) := (eq_ae _ _).1 (pack_rep _)

theorem ae_exists (U : FreeUltra) {X : Nat → Type u} (default : ∀ n, X n)
    (R : ∀ n, X n → Prop) :
    U.large (fun n => ∃ y, R n y) ↔ ∃ f : ∀ n, X n, U.large (fun n => R n (f n)) := by
  classical
  constructor
  · intro ex
    let f := fun n => if h : ∃ y, R n y then h.choose else default n
    exact ⟨f,U.up ex (fun n h => by simpa [f,h] using h.choose_spec)⟩
  · rintro ⟨f,h⟩; exact U.up h (fun n yes => ⟨f n,yes⟩)

noncomputable def ultraproduct (U : FreeUltra) (P : Nat → Raw.{u,v}) : Raw where
  T := Ultra U (fun n => (P n).T)
  H := Ultra U (fun n => (P n).H)
  lt x y := U.large (fun n => (P n).lt (rep x n) (rep y n))
  inc x b := U.large (fun n => (P n).inc (rep x n) (rep b n))
  atom k x := U.large (fun n => (P n).atom k (rep x n))

theorem binary_pack_iff {U : FreeUltra} {X : Nat → Type u} {Y : Nat → Type v}
    (R : ∀ n, X n → Y n → Prop) (x : ∀ n, X n) (y : ∀ n, Y n) :
    U.large (fun n => R n (rep (pack U x) n) (rep (pack U y) n)) ↔ U.large (fun n => R n (x n) (y n)) :=
  U.ae_congr (U.up (U.inter (ae_rep_pack U x) (ae_rep_pack U y))
    (fun n h => by rw [h.1,h.2]))

/-- Every formula, with arbitrary finite time and history assignments. -/
theorem los (U : FreeUltra) (P : Nat → Raw.{u,v}) (baseT : ∀ n,(P n).T) (baseH : ∀ n,(P n).H)
    {m h} (φ : Formula m h) (t : Fin m → ∀ n, (P n).T) (b : Fin h → ∀ n, (P n).H) :
    (ultraproduct U P).eval φ (fun i => pack U (t i)) (fun j => pack U (b j)) ↔
    U.large (fun n => (P n).eval φ (fun i => t i n) (fun j => b j n)) := by
  induction φ with
  | lt i j => exact binary_pack_iff (fun n => (P n).lt) (t i) (t j)
  | inc i j => exact binary_pack_iff (fun n => (P n).inc) (t i) (b j)
  | atom k i => exact U.ae_congr (U.up (ae_rep_pack U (t i)) (fun n eq => by
      change (P n).atom k (rep (pack U (t i)) n) ↔ (P n).atom k (t i n); rw [eq]))
  | eqT i j => exact eq_ae _ _
  | eqH i j => exact eq_ae _ _
  | bot => exact ⟨False.elim,U.proper⟩
  | neg a ih => exact (not_congr (ih t b)).trans (U.neg_iff _).symm
  | and a c ih jh => exact (and_congr (ih t b) (jh t b)).trans (U.and_iff _ _).symm
  | someT a ih =>
    let v := fun f => assign f t
    have packE (f : ∀ n,(P n).T) : (fun i => pack U (v f i)) = assign (pack U f) (fun i => pack U (t i)) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    have nE (f : ∀ n,(P n).T) (n) : (fun i => v f i n) = assign (f n) (fun i => t i n) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    have bridge (f : ∀ n,(P n).T) := ih (v f) b
    simp only [packE,nE] at bridge
    constructor
    · rintro ⟨x,hx⟩
      exact (ae_exists U baseT _).2 ⟨rep x,(bridge (rep x)).1 (by rw [show pack U (rep x) = x from pack_rep (U:=U) (X:=fun n => (P n).T) x]; exact hx)⟩
    · intro ex; obtain ⟨f,hf⟩ := (ae_exists U baseT _).1 ex
      exact ⟨pack U f,(bridge f).2 hf⟩
  | someH a ih =>
    let v := fun f => assign f b
    have packE (f : ∀ n,(P n).H) : (fun i => pack U (v f i)) = assign (pack U f) (fun i => pack U (b i)) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    have nE (f : ∀ n,(P n).H) (n) : (fun i => v f i n) = assign (f n) (fun i => b i n) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    have bridge (f : ∀ n,(P n).H) := ih t (v f)
    simp only [packE,nE] at bridge
    constructor
    · rintro ⟨x,hx⟩
      exact (ae_exists U baseH _).2 ⟨rep x,(bridge (rep x)).1 (by rw [show pack U (rep x) = x from pack_rep (U:=U) (X:=fun n => (P n).H) x]; exact hx)⟩
    · intro ex; obtain ⟨f,hf⟩ := (ae_exists U baseH _).1 ex
      exact ⟨pack U f,(bridge f).2 hf⟩

end Ockhamist.FO

