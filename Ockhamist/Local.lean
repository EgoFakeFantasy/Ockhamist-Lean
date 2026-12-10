import Ockhamist.Compact

namespace Ockhamist

/-- A compact clopen basis on the *relative* incidence space K = I(D).
Each relative basis block has an ambient formula-definable extension: the
equivalence below is required only at indices in K. -/
structure ParameterSpace {M : Model} (S : Spectrum M) (D : S.Node) where
  basis : CompactBlocks.{_,0} {i // Incident S D i}
  extensionOf : ∀ b : basis.Block, ∃ (V : S.Component → Prop) (χ : Form),
    (∀ p : Occ M, Holds M χ p ↔ V (S.component p.h)) ∧
    ∀ i : {i // Incident S D i}, basis.mem b i ↔ V i.val

def HasGuard {M : Model} (S : Spectrum M) (D : S.Node) :=
  ∃ a, ExactGuard S D a

/-- R291: explicitly feed the actual guard from FI291.1 into the compact
    argument. A zero property is identified by the precise closed-defect
    identity, not by assuming existence of a zero. -/
theorem local_zero_dense {M : Model} (S : Spectrum M) (D : S.Node)
    (kernel : KernelAccess S D) (K : ParameterSpace S D)
    (form : Nat → Form) (zero : {i // Incident S D i} → Prop)
    (closed : ∀ n, K.basis.Closed (fun i => Defect S D (form n) i.val))
    (zerocrit : ∀ i : {i // Incident S D i}, zero i ↔ ∀ n, ¬ Defect S D (form n) i.val)
    (notGuard : ¬ HasGuard S D) :
    ∀ b, ∃ i, K.basis.mem b i ∧ zero i := by
  apply dense_zero_of_no_interior K.basis (fun n i => Defect S D (form n) i.val) zero closed _ zerocrit
  intro n b allbad
  obtain ⟨V, χ, defines, hb⟩ := K.extensionOf b
  obtain ⟨t, ht⟩ := K.basis.nonempty b
  exact notGuard ⟨.guard χ (form n), defect_block_guard S D kernel (form n) χ V defines
    ⟨t.val, (hb t).1 ht, t.property⟩
    (fun j hj hji => allbad ⟨j,hji⟩ ((hb ⟨j,hji⟩).2 hj))⟩

/-- LC291.1 as an interface theorem. The finite-LC argument RN285.5 is
    intentionally an explicit premise until that independent file is proved. -/
theorem local_zero {M : Model} (S : Spectrum M) (D : S.Node)
    (kernel : KernelAccess S D) (K : ParameterSpace S D)
    (form : Nat → Form) (zero : {i // Incident S D i} → Prop)
    (closed : ∀ n, K.basis.Closed (fun i => Defect S D (form n) i.val))
    (zerocrit : ∀ i : {i // Incident S D i}, zero i ↔ ∀ n, ¬ Defect S D (form n) i.val)
    (hits : ∃ i, Incident S D i)
    (finiteLC : HasGuard S D → ∃ i, zero i) : ∃ i, zero i := by
  classical
  by_cases hg : HasGuard S D
  · exact finiteLC hg
  · obtain ⟨j,hj⟩ := hits
    obtain ⟨b,_⟩ := K.basis.covers ⟨j,hj⟩
    obtain ⟨i,_,zi⟩ := local_zero_dense S D kernel K form zero closed zerocrit hg b
    exact ⟨i,zi⟩

end Ockhamist

