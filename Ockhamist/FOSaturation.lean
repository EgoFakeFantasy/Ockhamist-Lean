import Ockhamist.FirstOrder

namespace Ockhamist.FO

/-- Parameterized saturation with one free variable, expressed in the *actual*
two-sorted first-order syntax. Only two fixed parameters (the current x,h)
are needed; there is no original-language point-name parameter in Γ. -/
def FinSat {W : Type u} {T : Type v} (ev : W → T → Prop) :=
  ∀ Θ : T → Prop, (∀ L : List T, (∀ t ∈ L, Θ t) →
    ∃ w, ∀ t ∈ L, ev w t) → ∃ w, ∀ t, Θ t → ev w t

abbrev tEnv {P : Presentation} (x y : P.tree.Moment) : Fin 2 → P.tree.Moment :=
  assign y (fun _ : Fin 1 => x)
abbrev bEnv {P : Presentation} (b k : P.H) : Fin 2 → P.H :=
  assign k (fun _ : Fin 1 => b)

structure TwoSortSat (P : Presentation) : Prop where
  moment : ∀ x b, FinSat (fun y (φ : Formula 2 1) => Realize P φ (tEnv (P:=P) x y) (fun _ => b))
  history : ∀ x b, FinSat (fun k (φ : Formula 1 2) => Realize P φ (fun _ => x) (bEnv (P:=P) b k))

private theorem realizeTagged {W : Type u} {T : Type v} (ev : W → T → Prop) (s : FinSat ev)
    (Γ : Form → Prop) (guard : T) (st : Form → T)
    (fin : ∀ L : List Form, (∀ a ∈ L, Γ a) →
      ∃ w, ev w guard ∧ ∀ a ∈ L, ev w (st a)) :
    ∃ w, ev w guard ∧ ∀ a, Γ a → ev w (st a) := by
  classical
  let tagged (f : T) := ∃ a, Γ a ∧ f = st a
  let key (f : T) := if h : tagged f then h.choose else Form.bot
  have spec {f} (h : tagged f) : Γ (key f) ∧ f = st (key f) := by simpa [key,h] using h.choose_spec
  let Θ (f : T) := f = guard ∨ tagged f
  -- A finite list of FO tests has a finite list of tagged modal requests.
  obtain ⟨w,hw⟩ := s Θ (by
    intro L incl
    let relevant := L.filter (fun f => decide (tagged f))
    obtain ⟨w,wg,wf⟩ := fin (relevant.map key) (by
      intro a ha; obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
      exact (spec (of_decide_eq_true (List.mem_filter.mp hf).2)).1)
    refine ⟨w,fun f hf => ?_⟩
    rcases incl f hf with rfl | h
    · exact wg
    · have found : f ∈ relevant := List.mem_filter.mpr ⟨hf,decide_eq_true h⟩
      exact (spec h).2 ▸ wf _ (List.mem_map_of_mem found))
  exact ⟨w,hw guard (Or.inl rfl),fun a ha => hw (st a) (Or.inr ⟨a,ha,rfl⟩)⟩

inductive Dir where | f | p

def Dir.dom : Dir → Domain | .f => .f | .p => .p

def Dir.edge (P : Presentation) : Dir → P.tree.Moment → P.tree.Moment → Prop
  | .f => fun x y => P.tree.lt x y
  | .p => fun x y => P.tree.lt y x

def Dir.guard : Dir → Formula 2 1
  | .f => .and (.lt 1 0) (.inc 0 0)
  | .p => .and (.lt 0 1) (.inc 0 0)

theorem Dir.guard_spec (P : Presentation) (d : Dir) (x y : P.tree.Moment) (b : P.H) :
    Realize P d.guard (tEnv (P:=P) x y) (fun _ => b) ↔ d.edge P x y ∧ P.incidence y b := by
  cases d <;> exact Iff.rfl

theorem Dir.edge_spec {P : Presentation} (d : Dir) (p q : Occ P.model) :
    d.dom.reach p q ↔ p.h = q.h ∧ d.edge P p.x q.x := by
  cases d with
  | f => exact Iff.rfl
  | p => exact ⟨fun h => ⟨h.1.symm,h.2⟩,fun h => ⟨h.1.symm,h.2⟩⟩

private theorem time_sat {P : Presentation} (s : TwoSortSat P) (d : Dir) (p : Occ P.model)
    (Γ : Form → Prop) (fin : ∀ L : List Form, (∀ a ∈ L, Γ a) →
      ∃ q, d.dom.reach p q ∧ ∀ a ∈ L, Holds P.model a q) :
    ∃ q, d.dom.reach p q ∧ ∀ a, Γ a → Holds P.model a q := by
  obtain ⟨b,_,ep⟩ := P.onto_occ p
  have ph : P.history b = p.h := congrArg Occ.h ep
  let ev := fun y (f : Formula 2 1) => Realize P f (tEnv (P:=P) p.x y) (fun _ => b)
  let st := fun a => translate (m:=2) (h:=1) a 0 0
  obtain ⟨y,yg,ya⟩ := realizeTagged ev (s.moment p.x b) Γ d.guard st (by
    intro L incl
    obtain ⟨q,pq,qa⟩ := fin L incl
    obtain ⟨eq,edge⟩ := (d.edge_spec p q).1 pq
    have qh := ph.trans eq
    have hit : (P.history b).val q.x := qh ▸ q.through
    have e : P.occ q.x b hit = q := eq_of_occ rfl qh
    refine ⟨q.x,(d.guard_spec P p.x q.x b).2 ⟨edge,hit⟩,fun a ha => ?_⟩
    exact (translate_spec P a 0 0 (tEnv (P:=P) p.x q.x) (fun _ : Fin 1 => b) hit).2
      ((Iff.of_eq (congrArg (Holds P.model a) e)).2 (qa a ha)))
  obtain ⟨edge,hit⟩ := (d.guard_spec P p.x y b).1 yg
  exact ⟨P.occ y b hit,(d.edge_spec p _).2 ⟨ph.symm,edge⟩,fun a ha =>
    (translate_spec P a 0 0 (tEnv (P:=P) p.x y) (fun _ : Fin 1 => b) hit).1 (ya a ha)⟩

/-- R103.12 interface: ordinary two-sorted FO saturation implies actual
strict-F, strict-P and current-history saturation. No full-history sort is
silently added; the C-domain quantifier is over the given history objects. -/
theorem domain_saturated_of_FO {P : Presentation} (s : TwoSortSat P) : DomainSaturated P.model := by
  intro d p Γ fin
  cases d with
  | f => exact time_sat s .f p Γ fin
  | p => exact time_sat s .p p Γ fin
  | c =>
    obtain ⟨b,_,_⟩ := P.onto_occ p
    let ev := fun k (f : Formula 1 2) => Realize P f (fun _ => p.x) (bEnv (P:=P) b k)
    let st := fun a => translate (m:=1) (h:=2) a 0 0
    obtain ⟨k,hit,all⟩ := realizeTagged ev (s.history p.x b) Γ (.inc 0 0) st (by
      intro L incl
      obtain ⟨q,pq,qa⟩ := fin L incl
      obtain ⟨k,hk,eq⟩ := P.onto_occ q
      have e : p.x = q.x := pq
      have inc : P.incidence p.x k := e.symm ▸ hk
      have eh : P.history k = q.h := congrArg Occ.h eq
      have e' : P.occ p.x k inc = q := eq_of_occ e eh
      exact ⟨k,inc,fun a ha =>
        (translate_spec P a 0 0 (fun _ : Fin 1 => p.x) (bEnv (P:=P) b k) inc).2
          ((Iff.of_eq (congrArg (Holds P.model a) e')).2 (qa a ha))⟩)
    exact ⟨P.occ p.x k hit,rfl,fun a ha =>
      (translate_spec P a 0 0 (fun _ : Fin 1 => p.x) (bEnv (P:=P) b k) hit).1 (all a ha)⟩

end Ockhamist.FO

