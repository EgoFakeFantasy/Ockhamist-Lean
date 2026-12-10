import Ockhamist.Legal

namespace Ockhamist.FO
open Foundation
universe u v

/-- Tags encode typed two-sorted FO expressions in the already enumerated
modal expression trees, without adding any object-language symbols. -/
def code : {m h : Nat} → Formula m h → Form
  | _,_,.lt i j => .conj (.atom 0) (.conj (.atom i.val) (.atom j.val))
  | _,_,.eqT i j => .conj (.atom 1) (.conj (.atom i.val) (.atom j.val))
  | _,_,.eqH i j => .conj (.atom 2) (.conj (.atom i.val) (.atom j.val))
  | _,_,.inc i j => .conj (.atom 3) (.conj (.atom i.val) (.atom j.val))
  | _,_,.atom n i => .conj (.atom 4) (.conj (.atom n) (.atom i.val))
  | _,_,.bot => .bot
  | _,_,.neg a => .neg (code a)
  | _,_,.and a b => .conj (.atom 5) (.conj (code a) (code b))
  | _,_,.someT a => .future (code a)
  | _,_,.someH a => .past (code a)

theorem code_inj {m h} (f g : Formula m h) (eq : code f = code g) : f = g := by
  induction f with
  | lt | eqT | eqH | inc | atom | bot =>
    cases g <;> simp [code,Fin.ext_iff] at eq ⊢ <;> assumption
  | neg a ih | someT a ih | someH a ih =>
    cases g <;> simp [code] at eq ⊢; exact ih _ eq
  | and a b ia ib =>
    cases g <;> simp [code] at eq ⊢; exact ⟨ia _ eq.1, ib _ eq.2⟩

noncomputable def foAt (m h n : Nat) : Formula m h := by
  classical
  exact if h : ∃ f : Formula m h, code f = formulaAt n then h.choose else .bot

theorem foAt_onto {m h} (f : Formula m h) : ∃ n, foAt m h n = f := by
  obtain ⟨n,eq⟩ := formulaAt_surjective (code f)
  have ex : ∃ g : Formula m h, code g = formulaAt n := ⟨f,eq.symm⟩
  exact ⟨n,by
    classical
    simpa only [foAt,dif_pos ex] using code_inj _ f (ex.choose_spec.trans eq)⟩

/-- Single-variable countable saturation. -/
def SeqSat {W : Type u} {T : Type v} (ev : W → T → Prop) :=
  ∀ φ : Nat → T, (∀ k, ∃ w, ∀ j, j < k → ev w (φ j)) → ∃ w, ∀ j, ev w (φ j)

theorem finSat_of_seqSat {W : Type u} {T : Type v} (ev : W → T → Prop) (e : Nat → T)
    (onto : ∀ t, ∃ n, e n = t) (s : SeqSat ev) : FinSat ev := by
  classical
  intro Θ fin
  by_cases nonempty : ∃ t, Θ t
  · obtain ⟨base,ok⟩ := nonempty
    let φ := fun n => if Θ (e n) then e n else base
    have good (n) : Θ (φ n) := by by_cases h : Θ (e n) <;> simp [φ,h,ok]
    obtain ⟨w,hw⟩ := s φ (by
      intro k
      obtain ⟨w,all⟩ := fin ((List.range k).map φ) (by
        intro f hf; obtain ⟨n,_,rfl⟩ := List.mem_map.mp hf; exact good n)
      exact ⟨w,fun j hj => all _ (List.mem_map_of_mem (List.mem_range.mpr hj))⟩)
    refine ⟨w,fun f hf => ?_⟩
    obtain ⟨n,hn⟩ := onto f
    simpa [φ,hn,hf] using hw n
  · obtain ⟨w,_⟩ := fin [] (by simp)
    exact ⟨w,fun f hf => (nonempty ⟨f,hf⟩).elim⟩

theorem seqSat_ultra {W : Nat → Type u} {T : Type v} (U : FreeUltra) (base : ∀ n, W n)
    (ev : Ultra U W → T → Prop) (localEv : ∀ n, W n → T → Prop)
    (bridge : ∀ f t, ev (pack U f) t ↔ U.large (fun n => localEv n (f n) t)) : SeqSat ev := by
  intro φ fin
  obtain ⟨f,hf⟩ := countable_diagonal U base (fun j n v => localEv n v (φ j)) (by
    intro k
    obtain ⟨v,h⟩ := fin k
    refine ⟨rep v,fun j hj => (bridge (rep v) (φ j)).1 ?_⟩
    rw [show pack U (rep v) = v from pack_rep (U:=U) (X:=W) v]; exact h j hj)
  exact ⟨pack U f,fun j => (bridge f (φ j)).2 (hf j)⟩

theorem presentation_los (U : FreeUltra) (A : Nat → Presentation.{u,v}) (dT : ∀ n,(A n).tree.Moment)
    (dH : ∀ n,(A n).H) {m h} (φ : Formula m h)
    (t : Fin m → ∀ n, (A n).tree.Moment) (k : Fin h → ∀ n, (A n).H) :
    Realize (ultraPresentation U A dT dH) φ (fun i => pack U (t i)) (fun j => pack U (k j))
    ↔ U.large (fun n => Realize (A n) φ (fun i => t i n) (fun j => k j n)) := by
  apply (underlying_eval (P:=ultraPresentation U A dT dH) φ _ _).symm.trans
  apply (los U (fun n => underlying (A n)) dT dH φ t k).trans
  exact U.ae_congr (U.up U.top (fun n _ => underlying_eval (P:=A n) φ _ _))

theorem pack_two (U : FreeUltra) {X : Nat → Type u} (v w : ∀ n, X n) :
    (fun i => pack U (two v w i)) = two (pack U v) (pack U w) := by
  funext i; refine Fin.cases rfl (fun j => rfl) i

theorem apply_two {X : Nat → Type u} (v w : ∀ n, X n) (n) :
    (fun i => two v w i n) = two (v n) (w n) := by
  funext i; refine Fin.cases rfl (fun j => rfl) i

/-- Every legal anchored sequence has an actual countably saturated legal
ultraproduct for both sorts; one variable may range over moments or displayed
history objects. No saturation/compactness theorem is postulated. -/
theorem ultra_twoSortSat (U : FreeUltra) (A : Nat → Presentation.{u,v}) (dT : ∀ n,(A n).tree.Moment)
    (dH : ∀ n,(A n).H) : TwoSortSat (ultraPresentation U A dT dH) := by
  let Q := ultraPresentation U A dT dH
  constructor
  · intro x b
    apply finSat_of_seqSat _ (foAt 2 1) foAt_onto
    apply seqSat_ultra U dT _ (fun n y φ => Realize (A n) φ (two y (rep x n)) (one (rep b n)))
    intro f φ
    have e := presentation_los U A dT dH φ (two f (rep x)) (one (rep b))
    have ex : pack U (rep x) = x := pack_rep (U:=U) (X:=fun n => (A n).tree.Moment) x
    have eb : pack U (rep b) = b := pack_rep (U:=U) (X:=fun n => (A n).H) b
    have et : (fun i => pack U (two f (rep x) i)) = tEnv (P:=Q) x (pack U f) := by
      funext i; exact Fin.cases rfl (fun _ => ex) i
    have eh : (fun i : Fin 1 => pack U (one (rep b) i)) = one b := funext (fun _ => eb)
    apply Iff.trans (Iff.of_eq (congr (congrArg (Realize Q φ) et) eh)).symm
    apply e.trans
    exact U.ae_congr (U.up U.top (fun n _ => by simp only [apply_two,one]; exact Iff.rfl))
  · intro x b
    apply finSat_of_seqSat _ (foAt 1 2) foAt_onto
    apply seqSat_ultra U dH _ (fun n k φ => Realize (A n) φ (one (rep x n)) (two k (rep b n)))
    intro f φ
    have e := presentation_los U A dT dH φ (one (rep x)) (two f (rep b))
    have ex : pack U (rep x) = x := pack_rep (U:=U) (X:=fun n => (A n).tree.Moment) x
    have eb : pack U (rep b) = b := pack_rep (U:=U) (X:=fun n => (A n).H) b
    have et : (fun i : Fin 1 => pack U (one (rep x) i)) = one x := funext (fun _ => ex)
    have eh : (fun i => pack U (two f (rep b) i)) = bEnv (P:=Q) b (pack U f) := by
      funext i; exact Fin.cases rfl (fun _ => eb) i
    apply Iff.trans (Iff.of_eq (congr (congrArg (Realize Q φ) et) eh)).symm
    apply e.trans
    exact U.ae_congr (U.up U.top (fun n _ => by simp only [apply_two,one]; exact Iff.rfl))

end Ockhamist.FO

