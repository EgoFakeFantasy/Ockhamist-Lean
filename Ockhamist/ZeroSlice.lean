import Ockhamist.GuardedLC

namespace Ockhamist

def Settled (M : Model) (a : Form) := ∀ ⦃p q : Occ M⦄,
  p.sameMoment q → (Holds M a p ↔ Holds M a q)

private theorem settled_allOf {M : Model} (L : List Form)
    (s : ∀ a ∈ L, Settled M a) : Settled M (Form.allOf L) := by
  intro p q eq
  rw [holds_allOf,holds_allOf]
  exact ⟨fun h a ha => (s a ha eq).1 (h a ha),fun h a ha => (s a ha eq).2 (h a ha)⟩

private theorem compare_hist {M : Model} {p q : Occ M} (eq : p.h = q.h) :
    p.nonEarlier q ∨ q.later p := by
  rcases p.h.property.1 p.through (eq ▸ q.through) with e | f | b
  · exact Or.inl (Or.inl (eq_of_occ e eq))
  · exact Or.inl (Or.inr ⟨eq,f⟩)
  · exact Or.inr ⟨eq.symm,b⟩

/-- The guarded branch obtains a zero component, not merely an abstract
promise that finite LC implies Z. Modal saturation selects exact full colours;
source separation then identifies same-colour slice types. -/
theorem concrete_FI {M : Model} (sat : DomainSaturated M) (S : Spectrum M)
    (D : S.Node) (Γ : Form → Prop) (kernel : KernelAccess S D)
    (locus : ∀ p : Occ M, S.node p.x = D ↔ ∀ a, Γ a → Holds M a p)
    (components : ∀ p q : Occ M, S.component p.h = S.component q.h ↔ idx p = idx q)
    (p₀ : Occ M) (pd : S.node p₀.x = D) (valid : ∀ c : Cycle, Holds M c.schema p₀)
    (g : Form) (guard : ExactGuard S D g) :
    ∃ i : Param (M:=M) Γ, ReflexiveSlice Γ i.val := by
  classical
  obtain ⟨k,pk,requests⟩ := guarded_all_responses sat S D kernel g guard p₀ pd valid
  have kd : S.node k.x = D := pk ▸ pd
  let j := S.component k.h
  have colors (p q : Occ M) (hp : AtNode S D j p) (hq : AtNode S D j q) :
      ∃ r, p.later r ∧ AtNode S D j r ∧ SameColour r q := by
    obtain ⟨y,ky,yp⟩ := idx_image sat ((components p k).1 hp.2) (show p.h = p.h from rfl)
    have yd : S.node y.x = D := (locus y).2 (fun a ha => (yp a).2 ((locus p).1 hp.1 a ha))
    have sampled (f : Form) (settled : Settled M f) (qf : Holds M f q) :
        Holds M (.future f) p := by
      apply (yp (.future f)).1
      have test (z : Occ M) (hz : Holds M (.dia (.conj g f)) z) : Holds M f z := by
        obtain ⟨w,zw,_,fw⟩ := hz
        exact (settled zw).2 fw
      rcases compare_hist ky with after | before
      · obtain ⟨z,yz,b⟩ := requests f ⟨q,hq.1,qf⟩ y after (guard.2.1 y yd)
        exact ⟨z,yz,test z b⟩
      · obtain ⟨z,kz,b⟩ := requests f ⟨q,hq.1,qf⟩ k (Or.inl rfl) (guard.2.1 k kd)
        exact ⟨z,later_trans before kz,test z b⟩
    let Θ (f : Form) := Settled M f ∧ Holds M f q
    obtain ⟨r,pr,types⟩ := sat .f p Θ (by
      intro L incl
      obtain ⟨r,pr,allr⟩ := sampled (Form.allOf L)
        (settled_allOf L (fun a ha => (incl a ha).1))
        ((holds_allOf L q).2 (fun a ha => (incl a ha).2))
      exact ⟨r,pr,(holds_allOf L r).1 allr⟩)
    have rg : Holds M g r := types g ⟨guard.1,guard.2.1 q hq.1⟩
    have rd : S.node r.x = D := by
      rcases S.time_mono pr with e | e
      · exact e.symm.trans hp.1
      · exact (guard.2.2 r (hp.1 ▸ e) rg).elim
    refine ⟨r,pr,⟨rd,(congrArg S.component pr.1).symm.trans hp.2⟩,?_⟩
    intro a
    have sd : Settled M (.dia a) := fun {_ _} eq => dia_settled eq a
    exact ⟨fun ra => Classical.byContradiction (fun nq => types (.neg (.dia a))
      ⟨fun {_ _} eq => not_congr (sd eq),nq⟩ ra),
      fun qa => types (.dia a) ⟨sd,qa⟩⟩
  let i : Param Γ := ⟨idx k,k,rfl,(locus k).1 kd⟩
  refine ⟨i,?_⟩
  intro p q hp hq a qa
  obtain ⟨r,pr,rt⟩ := absorb_full_colours sat S D j colors p q
    ⟨(locus p).2 hp.2,(components p k).2 hp.1⟩ ⟨(locus q).2 hq.2,(components q k).2 hq.1⟩
  exact ⟨r,pr,(rt a).2 qa⟩

/-- Combined R291 local theorem. No branch now presupposes any zero,
a Baire property, closed-defect theorem, terminal-support absorption
or a finite-LC-to-zero black box. The displayed GS/CC source conditions
must still be instantiated for Reynolds' saturated source. -/
theorem every_cyclic_slice {M : Model} (sat : DomainSaturated M) (S : Spectrum M)
    (D : S.Node) (Γ : Form → Prop) (kernel : KernelAccess S D)
    (locus : ∀ p : Occ M, S.node p.x = D ↔ ∀ a, Γ a → Holds M a p)
    (components : ∀ p q : Occ M, S.component p.h = S.component q.h ↔ idx p = idx q)
    (p : Occ M) (pd : S.node p.x = D) (valid : ∀ c : Cycle, Holds M c.schema p) :
    ∃ i : Param (M:=M) Γ, ReflexiveSlice Γ i.val := by
  classical
  by_cases hg : HasGuard S D
  · obtain ⟨g,guard⟩ := hg
    exact concrete_FI sat S D Γ kernel locus components p pd valid g guard
  · let j : Param Γ := ⟨idx p,p,rfl,(locus p).1 pd⟩
    let b : Cylinder (M:=M) Γ := ⟨[],j,by simp [Cell]⟩
    obtain ⟨i,_,hi⟩ := concrete_nonFI sat S D Γ kernel locus components hg b
    exact ⟨i,hi⟩

end Ockhamist

