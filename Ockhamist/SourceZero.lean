import Ockhamist.Condensation

namespace Ockhamist.Canonical

def forward (M : Model) : Region M := (Domain.c.region M).comp (Domain.f.region M).refl
def backward (M : Model) : Region M := (Domain.c.region M).comp (Domain.p.region M).refl

theorem region_colour_test {M : Model} (R : Region M) (satR : R.Saturated) (p t : Occ M) :
    (∃ q, R.rel p q ∧ ColourEq q.x t.x) ↔
    (∀ f, Settled M f → Holds M f t → Holds M (R.test f) p) := by
  constructor
  · rintro ⟨q,pq,qt⟩ f fs ft
    obtain ⟨v,vq,fv⟩ := (qt f).2 ⟨t,rfl,ft⟩
    exact (R.spec p f).2 ⟨q,pq,(fs vq).1 fv⟩
  · intro h
    let Θ (f : Form) := Settled M f ∧ Holds M f t
    obtain ⟨q,pq,allq⟩ := satR p Θ (by
      intro L incl
      have sa : Settled M (Form.allOf L) := by
        intro y z yz
        rw [holds_allOf,holds_allOf]
        exact ⟨fun hs f hf => ((incl f hf).1 yz).1 (hs f hf),fun hs f hf => ((incl f hf).1 yz).2 (hs f hf)⟩
      obtain ⟨q,pq,allq⟩ := (R.spec p _).1
        (h (Form.allOf L) sa ((holds_allOf L t).2 (fun f hf => (incl f hf).2)))
      exact ⟨q,pq,(holds_allOf L q).1 allq⟩)
    refine ⟨q,pq,fun a => (dia_pos q a).symm.trans (Iff.trans ?_ (dia_pos t a))⟩
    have st : Settled M (.dia a) := fun {_ _} e => dia_settled e a
    refine ⟨fun qa => Classical.byContradiction (fun nta =>
      allq (.neg (.dia a)) ⟨fun {_ _} e => not_congr (st e),nta⟩ qa),fun ha => allq _ ⟨st,ha⟩⟩

theorem forward_iff {M : Model} (sat : DomainSaturated M) (p t : Occ M) :
    Pre p.x t.x ↔ ∃ q, (forward M).rel p q ∧ ColourEq q.x t.x := by
  constructor
  · rintro (e|⟨u,v,pu,uv,vt⟩)
    · exact ⟨p,⟨p,rfl,Or.inl rfl⟩,e⟩
    · obtain ⟨k,kp,ku⟩ := realize_colour sat u p.x pu.symm
      obtain ⟨r,kr,rv⟩ := (exact_image sat .f k (theory v)).1
        (fun a va => (ku (.future a)).2 ⟨v,uv,va⟩)
      exact ⟨r,⟨k,kp.symm,Or.inr kr⟩,(type_colour ((theory_eq_iff r v).1 rv)).trans vt⟩
  · rintro ⟨q,⟨k,pk,kq⟩,qt⟩
    rcases kq with rfl | future
    · exact Or.inl (pk ▸ qt)
    · exact Or.inr ⟨k,q,pk ▸ (ColourEq.refl p.x),future,qt⟩

theorem backward_iff {M : Model} (sat : DomainSaturated M) (p t : Occ M) :
    Pre t.x p.x ↔ ∃ q, (backward M).rel p q ∧ ColourEq q.x t.x := by
  constructor
  · rintro (eq|pr)
    · exact ⟨p,⟨p,rfl,Or.inl rfl⟩,eq.symm⟩
    · obtain ⟨a,ap,ta⟩ := before_ancestor sat p t.x pr
      exact ⟨a,⟨p,rfl,Or.inr ap⟩,ta.symm⟩
  · rintro ⟨q,⟨k,pk,kq⟩,qt⟩
    rcases kq with rfl | past
    · exact Or.inl (pk ▸ qt.symm)
    · exact Or.inr ⟨q,k,qt.symm,past,pk ▸ (ColourEq.refl p.x)⟩

def NodeTheory {M : Model} (t : Occ M) (a : Form) : Prop :=
  ∃ f, Settled M f ∧ Holds M f t ∧ (a = (forward M).test f ∨ a = (backward M).test f)

theorem node_theory {M : Model} (sat : DomainSaturated M) (p t : Occ M) :
    node p.x = node t.x ↔ ∀ a, NodeTheory t a → Holds M a p := by
  have sf : (forward M).Saturated := Region.comp_sat (Domain.c.sat_region sat)
    (Region.refl_sat (Domain.f.sat_region sat))
  have sb : (backward M).Saturated := Region.comp_sat (Domain.c.sat_region sat)
    (Region.refl_sat (Domain.p.sat_region sat))
  rw [node_iff sat,forward_iff sat p t,backward_iff sat p t,region_colour_test _ sf,region_colour_test _ sb]
  constructor
  · rintro ⟨fwd,bwd⟩ _ ⟨f,st,tf,(rfl|rfl)⟩
    · exact fwd f st tf
    · exact bwd f st tf
  · intro h
    exact ⟨fun f st tf => h _ ⟨f,st,tf,Or.inl rfl⟩,fun f st tf => h _ ⟨f,st,tf,Or.inr rfl⟩⟩

/-- LC291.1, with NO source-independent condensation/compactness/kernel
assumptions. Starting only from a legal three-domain-saturated source, an
actual cyclic colour and validity of the *ordinary finite* LC at that point,
one actual component touching its node has complete mutual strict future
access throughout the node slice. The conclusion quantifies over actual
occurrences and requires actual strict same-history witnesses. -/
theorem original_finite_LC_gives_actual_zero {M : Model} (sat : DomainSaturated M)
    (d : Occ M) (cyclic : Before d.x d.x) (lc : ∀ c : Cycle, Holds M c.schema d) :
    ∃ z : Occ M, node z.x = node d.x ∧ ∀ p q : Occ M,
      idx p = idx z → idx q = idx z → node p.x = node d.x → node q.x = node d.x →
      ∃ r : Occ M, p.later r ∧ SameType r q := by
  obtain ⟨i,zi⟩ := every_cyclic_slice sat (spectrum sat) (node d.x) (NodeTheory d)
    (cyclic_kernel sat d.x cyclic) (fun p => node_theory sat p d)
    (fun p q => comp_eq_idx p q) d rfl lc
  obtain ⟨z,ez,dz⟩ := i.property
  refine ⟨z,(node_theory sat z d).2 dz,?_⟩
  intro p q pi qi pd qd
  exact reflexiveSlice_actual sat (NodeTheory d) i.val zi p q
    ⟨pi.trans ez,(node_theory sat p d).1 pd⟩ ⟨qi.trans ez,(node_theory sat q d).1 qd⟩

end Ockhamist.Canonical

