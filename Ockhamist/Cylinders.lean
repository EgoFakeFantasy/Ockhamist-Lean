import Ockhamist.RealizedCompact
import Ockhamist.Compact

/-! The parameter space of components hitting a type-definable locus, built
as realized vectors of original E-coordinates. Its finite cylinders are
represented by finite original formulas. We prove the nested intersection
property, not assume it. -/
namespace Ockhamist

def TimeIndex (M : Model) :=
  {e : Form → Prop // ∃ p : Occ M, ∀ a, e a ↔ Holds M (.anyTime a) p}

def idx {M : Model} (p : Occ M) : TimeIndex M :=
  ⟨fun a => Holds M (.anyTime a) p, p, fun _ => Iff.rfl⟩

theorem idx_history {M : Model} {p q : Occ M} (h : p.h = q.h) : idx p = idx q :=
  Subtype.ext <| funext (fun a => propext (anyTime_history_constant h a))

def Meets {M : Model} (Γ : Form → Prop) (i : TimeIndex M) :=
  ∃ p : Occ M, idx p = i ∧ ∀ a, Γ a → Holds M a p

abbrev Param {M : Model} (Γ : Form → Prop) := {i : TimeIndex M // Meets Γ i}

abbrev Literal := Form × Bool

def Literal.tr (a : Literal) : Form :=
  if a.2 then .anyTime a.1 else .neg (.anyTime a.1)

def Literal.test {M : Model} (i : TimeIndex M) (a : Literal) : Prop :=
  if a.2 then i.val a.1 else ¬ i.val a.1

def Cell {M : Model} (t : List Literal) (i : TimeIndex M) :=
  ∀ a ∈ t, Literal.test i a

def chi (t : List Literal) : Form := Form.allOf (t.map Literal.tr)

theorem chi_spec {M : Model} (t : List Literal) (p : Occ M) :
    Holds M (chi t) p ↔ Cell t (idx p) := by
  unfold chi Cell
  rw [holds_allOf]
  simp only [List.forall_mem_map]
  have lt (a : Literal) : Holds M a.tr p ↔ Literal.test (idx p) a := by
    rcases a with ⟨f,b⟩; cases b <;> exact Iff.rfl
  exact ⟨fun h a ha => (lt a).1 (h a ha), fun h a ha => (lt a).2 (h a ha)⟩

def Cylinder {M : Model} (Γ : Form → Prop) :=
  {t : List Literal // ∃ i : Param (M:=M) Γ, Cell t i.val}

private theorem descend {K : Type} {P : Nat → K → Prop}
    (step : ∀ n j, P (n+1) j → P n j) {m n} (hn : n ≤ m) (i : K) : P m i → P n i := by
  induction m with
  | zero =>
    have e : n = 0 := by omega
    subst n; exact id
  | succ m ih =>
    rcases Nat.le_or_eq_of_le_succ hn with le | e
    · exact fun h => ih le (step m _ h)
    · subst n; exact id

private theorem finiteBound {X : Type} (A : X → Prop) (tags : Nat → X) (L : List X)
    (h : ∀ x ∈ L, A x ∨ ∃ n, x = tags n) :
    ∃ N, ∀ x ∈ L, A x ∨ ∃ n, n ≤ N ∧ x = tags n := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons b L ih =>
    obtain ⟨N,tail⟩ := ih (fun x hx => h x (by simp [hx]))
    rcases h b (by simp) with ok | ⟨k,eq⟩
    · exact ⟨N,by simpa only [List.forall_mem_cons] using And.intro (Or.inl ok) tail⟩
    · refine ⟨max k N,?_⟩
      rw [List.forall_mem_cons]
      refine ⟨Or.inr ⟨k,Nat.le_max_left _ _,eq⟩,?_⟩
      intro x hx
      rcases tail x hx with good | ⟨n,hn,he⟩
      · exact Or.inl good
      · exact Or.inr ⟨n,Nat.le_trans hn (Nat.le_max_right _ _),he⟩

/-- CC288 parameter compactness for any intersected family of type clopens.
    No restriction to definable *single-formula* nodes. -/
def cylinderBasis {M : Model} (sat : DomainSaturated M) (Γ : Form → Prop) :
    CompactBlocks.{0,0} (Param (M:=M) Γ) where
  Block := Cylinder (M:=M) Γ
  mem b i := Cell b.val i.val
  nonempty b := b.property
  covers i := ⟨⟨[],i,by simp [Cell]⟩,by simp [Cell]⟩
  inter_at b c i hb hc := by
    have h : Cell (b.val ++ c.val) i.val := by
      intro a ha
      exact (List.mem_append.mp ha).elim (hb a) (hc a)
    exact ⟨⟨_,i,h⟩,h,fun _ hj a ha => hj a (List.mem_append_left _ ha),
      fun _ hj a ha => hj a (List.mem_append_right _ ha)⟩
  compact_nested W step := by
    let tags := fun n => chi (W n).val
    let Δ (a : Form) := Γ a ∨ ∃ n, a = tags n
    obtain ⟨i₀,_⟩ := (W 0).property
    obtain ⟨p₀,_,_⟩ := i₀.property
    have sv : ∃ p : Occ M, ∀ a, Δ a → Holds M a p := by
      apply global_type_compact sat p₀
      intro L incl
      obtain ⟨N,bs⟩ := finiteBound Γ tags L incl
      obtain ⟨j,jN⟩ := (W N).property
      obtain ⟨q,eq,good⟩ := j.property
      refine ⟨q,?_⟩
      intro a ha
      rcases bs a ha with g | ⟨n,hn,rfl⟩
      · exact good a g
      · exact (chi_spec _ q).2 (eq ▸ descend (P:=fun n i => Cell (W n).val i.val) step hn j jN)
    obtain ⟨p,hp⟩ := sv
    refine ⟨⟨idx p,p,rfl,fun a h => hp a (Or.inl h)⟩,fun n => ?_⟩
    exact (chi_spec _ p).1 (hp _ (Or.inr ⟨n,rfl⟩))


/-- Literal at coordinate a in the component vector i. -/
noncomputable def signAt {M : Model} (i : TimeIndex M) (a : Form) : Literal := by
  classical
  exact (a, decide (i.val a))

theorem signAt_same {M : Model} (i j : TimeIndex M) (a : Form) :
    Literal.test j (signAt i a) ↔ (j.val a ↔ i.val a) := by
  classical
  by_cases h : i.val a <;> simp [signAt,Literal.test,h]

theorem tr_test {M : Model} (p : Occ M) (a : Literal) :
    Holds M a.tr p ↔ Literal.test (idx p) a := by
  rcases a with ⟨φ,b⟩; cases b <;> exact Iff.rfl

/-- This elementary form lets us impose an arbitrary indexed family of
constraints *in addition to* a type-definable locus, without any parameters
in the object language. -/
theorem realize_all_tests {M : Model} (sat : DomainSaturated M) (p₀ : Occ M)
    (Γ : Form → Prop) (tests : Form → Form)
    (fin : ∀ L : List Form, ∃ p : Occ M,
      (∀ a, Γ a → Holds M a p) ∧ ∀ j ∈ L, Holds M (tests j) p) :
    ∃ p : Occ M, (∀ a, Γ a → Holds M a p) ∧ ∀ j, Holds M (tests j) p := by
  classical
  let Δ (a : Form) := Γ a ∨ ∃ j, a = tests j
  let key (a : Form) := if h : ∃ j, a = tests j then h.choose else Form.bot
  have hk {a} (h : ∃ j, a = tests j) : a = tests (key a) := by
    simpa [key,h] using h.choose_spec
  obtain ⟨q,hq⟩ := global_type_compact sat p₀ Δ (by
    intro L incl
    obtain ⟨p,gp,tp⟩ := fin (L.map key)
    refine ⟨p,fun a ha => ?_⟩
    rcases incl a ha with ga | t
    · exact gp a ga
    · exact (hk t) ▸ tp (key a) (List.mem_map_of_mem ha))
  exact ⟨q,(fun a ha => hq a (Or.inl ha)), fun j => hq _ (Or.inr ⟨j,rfl⟩)⟩

/-- Projection of a syntactically closed set of complete types to the
component space is closed. Uses compactness already proved from F/P/C. -/
theorem projection_closed {M : Model} (sat : DomainSaturated M)
    (Γ Δ : Form → Prop) : (cylinderBasis sat Γ).Closed (fun i => Meets Δ i.val) := by
  classical
  intro i miss
  obtain ⟨p₀,_,_⟩ := i.property
  let tests (a : Form) := (signAt i.val a).tr
  have obstruction : ∃ L : List Form, ¬ ∃ p : Occ M,
      (∀ a, Δ a → Holds M a p) ∧ ∀ j ∈ L, Holds M (tests j) p := by
    apply Classical.byContradiction
    intro none
    obtain ⟨p,gp,tp⟩ := realize_all_tests sat p₀ Δ tests (fun L =>
      Classical.byContradiction (fun h => none ⟨L,h⟩))
    apply miss
    refine ⟨p,Subtype.ext (funext fun a => propext ?_),gp⟩
    exact (signAt_same i.val (idx p) a).1 ((tr_test p _).1 (tp a))
  obtain ⟨L,no⟩ := obstruction
  let b := L.map (signAt i.val)
  have hi : Cell b i.val := by
    intro a ha
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp ha
    exact (signAt_same i.val i.val f).2 Iff.rfl
  refine ⟨⟨b,i,hi⟩,hi,?_⟩
  intro j hj ⟨q,eq,gq⟩
  apply no
  refine ⟨q,gq,fun a ha => (tr_test q _).2 ?_⟩
  exact eq ▸ hj (signAt i.val a) (List.mem_map_of_mem ha)

theorem two_projections_closed {M : Model} (sat : DomainSaturated M)
    (Γ Δ₁ Δ₂ : Form → Prop) :
    (cylinderBasis sat Γ).Closed (fun i => Meets Δ₁ i.val ∧ Meets Δ₂ i.val) := by
  classical
  intro i h
  by_cases h₁ : Meets Δ₁ i.val
  · obtain ⟨b,hi,safe⟩ := projection_closed sat Γ Δ₂ i (fun nh => h ⟨h₁,nh⟩)
    exact ⟨b,hi,fun j hj both => safe j hj both.2⟩
  · obtain ⟨b,hi,safe⟩ := projection_closed sat Γ Δ₁ i h₁
    exact ⟨b,hi,fun j hj both => safe j hj both.1⟩

end Ockhamist

