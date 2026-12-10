import Ockhamist.Local
import Ockhamist.Cylinders
import Ockhamist.Enumeration

/-! Concrete FI291.2. This version has no externally supplied basis, Baire
space, closed-defect or zero-characterization premise. The remaining source
contracts are the identified condensation and its complete-initial-kernel
access, explicitly named below. -/
namespace Ockhamist

def AtLocus {M : Model} (Γ : Form → Prop) (i : TimeIndex M) (p : Occ M) :=
  idx p = i ∧ ∀ a, Γ a → Holds M a p

def HitForm {M : Model} (Γ : Form → Prop) (i : TimeIndex M) (a : Form) :=
  ∃ p : Occ M, AtLocus Γ i p ∧ Holds M a p

def ClosedBad {M : Model} (Γ : Form → Prop) (i : TimeIndex M) (a : Form) :=
  HitForm Γ i a ∧ HitForm Γ i (.neg (.future a))

theorem hit_projection {M : Model} (Γ : Form → Prop) (i : TimeIndex M) (a : Form) :
    HitForm Γ i a ↔ Meets (fun b => Γ b ∨ b = a) i := by
  constructor
  · rintro ⟨p,⟨pi,pg⟩,pa⟩
    exact ⟨p,pi,fun b hb => hb.elim (pg b) (fun e => e ▸ pa)⟩
  · rintro ⟨p,pi,hp⟩
    exact ⟨p,⟨pi,fun b gb => hp b (Or.inl gb)⟩,hp a (Or.inr rfl)⟩

theorem closedBad_isClosed {M : Model} (sat : DomainSaturated M) (Γ : Form → Prop) (a : Form) :
    (cylinderBasis sat Γ).Closed (fun i => ClosedBad Γ i.val a) := by
  simpa only [ClosedBad, hit_projection] using
    two_projections_closed sat Γ (fun b => Γ b ∨ b = a) (fun b => Γ b ∨ b = .neg (.future a))

/-- All types in the slice have all types in the same slice within their
*strict* future image. Once an initial SCC exists, this says the slice is
precisely one reflexive SCC, not merely linearly arranged. -/
def ReflexiveSlice {M : Model} (Γ : Form → Prop) (i : TimeIndex M) :=
  ∀ p q : Occ M, AtLocus Γ i p → AtLocus Γ i q → TypeRel .f (theory p) (theory q)

theorem reflexiveSlice_iff {M : Model} (Γ : Form → Prop) (i : TimeIndex M) :
    ReflexiveSlice Γ i ↔ ∀ a, ¬ ClosedBad Γ i a := by
  constructor
  · intro h a bad
    obtain ⟨⟨q,qi,qa⟩,p,pi,pn⟩ := bad
    exact pn (h p q pi qi a qa)
  · intro no p q pi qi a qa
    exact Classical.byContradiction fun h => no a ⟨⟨q,qi,qa⟩,p,pi,h⟩

/-- Relation to the actual future, not only a formal/syntactic preorder. -/
theorem reflexiveSlice_actual {M : Model} (sat : DomainSaturated M)
    (Γ : Form → Prop) (i : TimeIndex M) (h : ReflexiveSlice Γ i)
    (p q : Occ M) (hp : AtLocus Γ i p) (hq : AtLocus Γ i q) :
    ∃ r : Occ M, p.later r ∧ SameType r q := by
  obtain ⟨r,pr,rt⟩ := (exact_image sat .f p (theory q)).1 (h p q hp hq)
  exact ⟨r,pr,(theory_eq_iff r q).1 rt⟩

/-- Tight integration: for every nonempty relative finite-coordinate cylinder
of components incident to a type-definable D, there is one real component
whose entire D slice is one reflexive strict-time SCC. -/
theorem concrete_nonFI {M : Model} (sat : DomainSaturated M) (S : Spectrum M)
    (D : S.Node) (Γ : Form → Prop) (kernel : KernelAccess S D)
    (locus : ∀ p : Occ M, S.node p.x = D ↔ ∀ a, Γ a → Holds M a p)
    (components : ∀ p q : Occ M, S.component p.h = S.component q.h ↔ idx p = idx q)
    (nonFI : ¬ HasGuard S D) :
    ∀ b : Cylinder (M:=M) Γ, ∃ i : Param (M:=M) Γ, Cell b.val i.val ∧ ReflexiveSlice Γ i.val := by
  apply dense_zero_of_no_interior (cylinderBasis sat Γ)
    (fun n i => ClosedBad Γ i.val (formulaAt n)) (fun i => ReflexiveSlice Γ i.val)
    (fun n => closedBad_isClosed sat Γ _) _ _
  · intro n b allbad
    let V (j : S.Component) := ∃ p : Occ M, S.component p.h = j ∧ Cell b.val (idx p)
    have defines (p : Occ M) : Holds M (chi b.val) p ↔ V (S.component p.h) := by
      rw [chi_spec]
      constructor
      · exact fun hp => ⟨p,rfl,hp⟩
      · rintro ⟨q,eq,hq⟩; exact ((components q p).1 eq) ▸ hq
    obtain ⟨i,hi⟩ := b.property
    obtain ⟨p,pi,pg⟩ := i.property
    have inside : V (S.component p.h) := ⟨p,rfl,pi ▸ hi⟩
    refine nonFI ⟨.guard (chi b.val) (formulaAt n),defect_block_guard S D kernel
      (formulaAt n) _ V defines ⟨_,inside,p,(locus p).2 pg,rfl⟩ ?_⟩
    intro j hj inc
    obtain ⟨q,qd,qj⟩ := inc
    let k : Param Γ := ⟨idx q,q,rfl,(locus q).1 qd⟩
    have hcell : Cell b.val k.val := (chi_spec _ q).1 ((defines q).2 (qj ▸ hj))
    have transHit (a : Form) (hh : HitForm Γ k.val a) : Slice S D j a := by
      obtain ⟨t,⟨ti,tg⟩,ta⟩ := hh
      exact ⟨t,(locus t).2 tg,((components t q).2 ti).trans qj,ta⟩
    obtain ⟨pos,neg⟩ := allbad k hcell
    exact ⟨transHit _ pos,transHit _ neg⟩
  · intro i
    rw [reflexiveSlice_iff]
    exact ⟨fun h n => h (formulaAt n), fun h a => by obtain ⟨k,rfl⟩ := formulaAt_surjective a; exact h k⟩

end Ockhamist

