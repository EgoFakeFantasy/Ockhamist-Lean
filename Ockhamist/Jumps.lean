import Ockhamist.AttachmentHist

namespace Ockhamist.Canonical
universe u v

/-- If the second condensation node is not below the first, one *original
finite settled formula* holds at the second representative and at no
occurrence at a node beneath the first. -/
theorem separate_downset {M : Model} (sat : DomainSaturated M) (x y : Occ M)
    (no : ¬ Sub (node y.x) (node x.x)) :
    ∃ f : Form, Holds M f y ∧ ∀ z : Occ M, Sub (node z.x) (node x.x) → ¬ Holds M f z := by
  classical
  have sb := Region.comp_sat (Domain.c.sat_region sat) (Region.refl_sat (Domain.p.sat_region sat))
  have tests (z : Occ M) : Sub (node z.x) (node x.x) ↔
      ∀ f, Settled M f → Holds M f z → Holds M ((backward M).test f) x :=
    (sub_iff sat).trans ((backward_iff sat x z).trans (region_colour_test (backward M) sb x z))
  have h : ¬ ∀ f, Settled M f → Holds M f y → Holds M ((backward M).test f) x :=
    fun hf => no ((tests y).2 hf)
  obtain ⟨f,nf⟩ := Classical.not_forall.mp h
  have st : Settled M f := Classical.byContradiction (fun notst => nf (fun a => (notst a).elim))
  have fy : Holds M f y := Classical.byContradiction (fun notfy => nf (fun _ a => (notfy a).elim))
  exact ⟨f,fy,fun z le fz => nf (fun _ _ => (tests z).1 le f st fz)⟩

noncomputable def representative {M : Model} (N : Node M) : Occ M := by
  let x := N.property.choose
  have covered := M.covering x
  exact ⟨x,covered.choose,covered.choose_spec.1,covered.choose_spec.2⟩

theorem representative_node {M : Model} (N : Node M) : node (representative N).x = N :=
  Subtype.ext N.property.choose_spec.symm

/-- Stronger order form of OA287.1: any pairwise nonoverlapping family of
strict jumps on a single line injects into ℕ. In particular the consecutive
jumps of a purported strictly increasing ω₁ sequence are impossible. This
does not claim arbitrary linearly ordered node families are countable. -/
theorem disjoint_jumps_countable {M : Model} (sat : DomainSaturated M) {I : Type v}
    (lo hi : I → Node M) (jump : ∀ i, Strict (lo i) (hi i))
    (sep : ∀ i j, i=j ∨ Sub (hi i) (lo j) ∨ Sub (hi j) (lo i)) :
    ∃ e : I → Nat, ∀ i j, e i = e j → i = j := by
  classical
  have pick (i) := separate_downset sat (representative (lo i)) (representative (hi i))
    (by rw [representative_node,representative_node]; exact (jump i).2)
  let f := fun i => (pick i).choose
  have holds (i) : Holds M (f i) (representative (hi i)) := (pick i).choose_spec.1
  have nH (i j) (le : Sub (hi i) (lo j)) : ¬ Holds M (f j) (representative (hi i)) :=
    (pick j).choose_spec.2 _ (by rw [representative_node,representative_node]; exact le)
  let code := fun i => (formulaAt_surjective (f i)).choose
  have decode (i) : formulaAt (code i) = f i := (formulaAt_surjective (f i)).choose_spec
  refine ⟨code,fun i j hij => ?_⟩
  have eq := (decode i).symm.trans ((congrArg formulaAt hij).trans (decode j))
  rcases sep i j with ij|ij|ji
  · exact ij
  · exact (nH i j ij (eq ▸ holds i)).elim
  · exact (nH j i ji (eq.symm ▸ holds j)).elim

end Ockhamist.Canonical

