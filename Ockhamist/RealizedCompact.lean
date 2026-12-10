import Ockhamist.Saturation

/-! A compactness transport lemma. A genuine same-history/current modal path
can be composed without any infinite-formula connective. This discharges
global finite-type compactness of the realized spectrum from actual F/P/C
saturation and connected past. -/
namespace Ockhamist

theorem holds_disj {M : Model} (a b : Form) (p : Occ M) :
    Holds M (a.disj b) p ↔ Holds M a p ∨ Holds M b p := by
  classical
  change (¬(¬Holds M a p ∧ ¬Holds M b p)) ↔ _
  constructor
  · intro h; by_cases ha : Holds M a p
    · exact Or.inl ha
    · exact Or.inr (Classical.byContradiction (fun hb => h ⟨ha,hb⟩))
  · intro h hn; exact h.elim hn.1 hn.2

structure Region (M : Model) where
  rel : Occ M → Occ M → Prop
  test : Form → Form
  spec : ∀ p a, Holds M (test a) p ↔ ∃ q, rel p q ∧ Holds M a q

def Region.Saturated {M : Model} (A : Region M) := ∀ p (Γ : Form → Prop),
  (∀ L : List Form, (∀ a ∈ L, Γ a) →
    ∃ q, A.rel p q ∧ ∀ a ∈ L, Holds M a q) →
    ∃ q, A.rel p q ∧ ∀ a, Γ a → Holds M a q

def Domain.region (d : Domain) (M : Model) : Region M :=
  ⟨d.reach, d.modal, d.holds_modal⟩

theorem Domain.sat_region (d : Domain) {M : Model} (sat : DomainSaturated M) :
    (d.region M).Saturated := sat d

def Region.refl {M : Model} (A : Region M) : Region M where
  rel p q := p = q ∨ A.rel p q
  test a := a.disj (A.test a)
  spec p a := by
    rw [holds_disj, A.spec]
    constructor
    · rintro (ha | ⟨q,hq,ha⟩)
      · exact ⟨p,Or.inl rfl,ha⟩
      · exact ⟨q,Or.inr hq,ha⟩
    · rintro ⟨q,(rfl|hq),ha⟩
      · exact Or.inl ha
      · exact Or.inr ⟨q,hq,ha⟩

theorem Region.refl_sat {M : Model} {A : Region M} (s : A.Saturated) :
    A.refl.Saturated := by
  classical
  intro p Γ fin
  by_cases own : ∀ a, Γ a → Holds M a p
  · exact ⟨p,Or.inl rfl,own⟩
  · have miss : ∃ a, Γ a ∧ ¬ Holds M a p := by
      apply Classical.byContradiction; intro nope
      exact own (fun a ha => Classical.byContradiction (fun h => nope ⟨a,ha,h⟩))
    obtain ⟨a, ga, pa⟩ := miss
    obtain ⟨q,pq,good⟩ := s p Γ (by
      intro L incl
      obtain ⟨q,pr,sat⟩ := fin (a :: L) (by simpa only [List.forall_mem_cons] using And.intro ga incl)
      rcases pr with rfl | reach
      · exact (pa (sat a (by simp))).elim
      · exact ⟨q,reach, fun b hb => sat b (by simp [hb])⟩)
    exact ⟨q,Or.inr pq,good⟩

def Region.comp {M : Model} (A B : Region M) : Region M where
  rel p q := ∃ r, A.rel p r ∧ B.rel r q
  test a := A.test (B.test a)
  spec p a := by
    rw [A.spec]
    constructor
    · rintro ⟨r,pr,mr⟩
      obtain ⟨q,rq,qa⟩ := (B.spec r a).1 mr
      exact ⟨q,⟨r,pr,rq⟩,qa⟩
    · rintro ⟨q,⟨r,pr,rq⟩,qa⟩
      exact ⟨r,pr,(B.spec r a).2 ⟨q,rq,qa⟩⟩

/-- General modal-path saturation: select one intermediate point by saturating
the finite-conjunction modal tests, then saturate its actual successor domain. -/
theorem Region.comp_sat {M : Model} {A B : Region M}
    (sa : A.Saturated) (sb : B.Saturated) : (A.comp B).Saturated := by
  classical
  intro p Γ fin
  let Δ (a : Form) := ∃ L : List Form, (∀ b ∈ L, Γ b) ∧ a = B.test (Form.allOf L)
  let witness (a : Form) : List Form := if h : Δ a then h.choose else []
  have hw {a} (ha : Δ a) : (∀ b ∈ witness a, Γ b) ∧ a = B.test (Form.allOf (witness a)) := by
    simpa [witness,ha] using ha.choose_spec
  have first (T : List Form) (incl : ∀ a ∈ T, Δ a) :
      ∃ r, A.rel p r ∧ ∀ a ∈ T, Holds M a r := by
    obtain ⟨q,⟨r,pr,rq⟩,qs⟩ := fin (T.flatMap witness) (by
      intro b hb
      obtain ⟨a,ha,hab⟩ := List.mem_flatMap.mp hb
      exact (hw (incl a ha)).1 b hab)
    refine ⟨r,pr,fun a ha => ?_⟩
    have tt := hw (incl a ha)
    rw [tt.2]
    exact (B.spec r _).2 ⟨q,rq,(holds_allOf (witness a) q).2
      (fun b hb => qs b (List.mem_flatMap.mpr ⟨a,ha,hb⟩))⟩
  obtain ⟨r,pr,rt⟩ := sa p Δ first
  obtain ⟨q,rq,sq⟩ := sb r Γ (by
    intro L incl
    obtain ⟨q,rq,hq⟩ := (B.spec r _).1 (rt _ ⟨L,incl,rfl⟩)
    exact ⟨q,rq,(holds_allOf L q).1 hq⟩)
  exact ⟨q,⟨r,pr,rq⟩,sq⟩

def pastForkFuture (M : Model) : Region M :=
  ((Domain.p.region M).refl).comp ((Domain.c.region M).comp ((Domain.f.region M).refl))

theorem pastForkFuture_total {M : Model} (p q : Occ M) :
    (pastForkFuture M).rel p q := by
  obtain ⟨a,b,ap,ab,bq⟩ := common_past_route p q
  exact ⟨a,ap.imp Eq.symm id,b,ab,bq⟩

theorem global_type_compact {M : Model} (sat : DomainSaturated M) (p : Occ M)
    (Γ : Form → Prop) (fin : ∀ L : List Form, (∀ a ∈ L, Γ a) →
      ∃ q : Occ M, ∀ a ∈ L, Holds M a q) :
    ∃ q : Occ M, ∀ a, Γ a → Holds M a q := by
  have total : (pastForkFuture M).Saturated :=
    Region.comp_sat (Region.refl_sat (Domain.p.sat_region sat))
      (Region.comp_sat (Domain.c.sat_region sat) (Region.refl_sat (Domain.f.sat_region sat)))
  obtain ⟨q,_,hq⟩ := total p Γ (by
    intro L incl
    obtain ⟨q,hq⟩ := fin L incl
    exact ⟨q,pastForkFuture_total p q,hq⟩)
  exact ⟨q,hq⟩

end Ockhamist

