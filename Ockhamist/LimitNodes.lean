import Ockhamist.ActualAddress

namespace Ockhamist.Canonical
universe u v
variable {M : Model.{u}}

def UpTests (p t : Occ M) := ∀ f, Settled M f → Holds M f p → Holds M ((backward M).test f) t
def DownTests (p t : Occ M) := ∀ f, Settled M f → Holds M f t → Holds M ((forward M).test f) p

theorem sub_up (sat : DomainSaturated M) (p t : Occ M) : Sub (node p.x) (node t.x) ↔ UpTests p t :=
  (sub_iff sat).trans ((backward_iff sat t p).trans (region_colour_test _
    (Region.comp_sat (Domain.c.sat_region sat) (Region.refl_sat (Domain.p.sat_region sat))) _ _))

theorem sub_down (sat : DomainSaturated M) (p t : Occ M) : Sub (node p.x) (node t.x) ↔ DownTests p t :=
  (sub_iff sat).trans ((forward_iff sat p t).trans (region_colour_test _
    (Region.comp_sat (Domain.c.sat_region sat) (Region.refl_sat (Domain.f.sat_region sat))) _ _))

theorem before_tests (sat : DomainSaturated M) (p t : Occ M) :
    Before p.x t.x ↔ ∀ f, Settled M f → Holds M f p → Holds M (.past f) t := by
  apply Iff.trans _ (region_colour_test (Domain.p.region M) (Domain.p.sat_region sat) t p)
  constructor
  · intro bt; obtain ⟨q,qp,pq⟩ := before_ancestor sat t p.x bt
    exact ⟨q,qp,pq.symm⟩
  · rintro ⟨q,qt,qp⟩; exact ⟨q,t,qp.symm,qt,ColourEq.refl _⟩

def below {I : Type v} (s : I → Occ M) (i j : I) := Sub (node (s i).x) (node (s j).x)

structure Directed {I : Type v} (s : I → Occ M) : Prop where
  inhabited : Nonempty I
  pair : ∀ i j, ∃ k, below s i k ∧ below s j k

def Eventually {I : Type v} (s : I → Occ M) (f : Form) :=
  ∃ i, ∀ j, below s i j → Holds M f (s j)

private theorem finite_tail {I : Type v} (s : I → Occ M) (d : Directed s)
    (L : List Form) (inL : ∀ f ∈ L, Eventually s f) :
    ∃ i, ∀ j, below s i j → ∀ f ∈ L, Holds M f (s j) := by
  induction L with
  | nil => obtain ⟨i⟩ := d.inhabited; exact ⟨i,by simp⟩
  | cons f fs ih =>
    obtain ⟨k,kf⟩ := inL f (by simp)
    obtain ⟨m,mf⟩ := ih (fun x hx => inL x (List.mem_cons_of_mem _ hx))
    obtain ⟨n,kn,mn⟩ := d.pair k m
    refine ⟨n,fun j nj g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl|hg
    · exact kf j (fun x hx => nj _ (kn x hx))
    · exact mf j (fun x hx => nj _ (mn x hx)) g hg

/-- LP284.2, directly in the original modal spectrum. The same actual
occurrence is both the least node upper bound and adherent to the input
types; no external topological compactness/preorder closure is assumed. -/
theorem directed_lub {I : Type v} (sat : DomainSaturated M) (s : I → Occ M) (d : Directed s) :
    ∃ t : Occ M, (∀ i, Sub (node (s i).x) (node t.x)) ∧
      (∀ N : Node M, (∀ i, Sub (node (s i).x) N) → Sub (node t.x) N) ∧
      ∀ f, Holds M f t → ∃ i, Holds M f (s i) := by
  classical
  obtain ⟨i0⟩ := d.inhabited
  obtain ⟨t,tt⟩ := global_type_compact sat (s i0) (Eventually s) (by
    intro L each; obtain ⟨i,hi⟩ := finite_tail s d L each
    exact ⟨s i,hi i (fun _ h => h)⟩)
  refine ⟨t,?_,?_,?_⟩
  · intro i; apply (sub_up sat _ _).2
    intro f settled yes
    exact tt _ ⟨i,fun j ij => (sub_up sat _ _).1 ij f settled yes⟩
  · intro N bound
    let v := representative N
    have nv : node v.x = N := representative_node N
    rw [← nv]; apply (sub_down sat _ _).2
    intro f settled yes
    exact tt _ ⟨i0,fun j _ => (sub_down sat _ _).1 (nv ▸ bound j) f settled yes⟩
  · intro f yes
    apply Classical.byContradiction
    intro absent
    exact tt (.neg f) ⟨i0,fun j _ sj => absent ⟨j,sj⟩⟩ yes

/-- OB285.3 cyclicity: every nonempty directed family with a strict
successor above EACH member has a realized cyclic least upper bound.
The argument uses the closed strict predecessor tests of the SAME source. -/
theorem cyclic_lub {I : Type v} (sat : DomainSaturated M) (s : I → Occ M) (d : Directed s)
    (advance : ∀ i, ∃ j, Strict (node (s i).x) (node (s j).x)) :
    ∃ t : Occ M, Before t.x t.x ∧ (∀ i, Sub (node (s i).x) (node t.x)) ∧
      ∀ N : Node M, (∀ i, Sub (node (s i).x) N) → Sub (node t.x) N := by
  obtain ⟨t,upper,least,cluster⟩ := directed_lub sat s d
  have strict (i) : Before (s i).x t.x := by
    rcases (sub_iff sat).1 (upper i) with same | earlier
    · obtain ⟨j,ij⟩ := advance i
      have eq := node_colour sat same
      exact (ij.2 (fun x hx => eq ▸ upper j x hx)).elim
    · exact earlier
  refine ⟨t,(before_tests sat t t).2 ?_,upper,least⟩
  intro f settled ft
  obtain ⟨i,fi⟩ := cluster f ft
  exact (before_tests sat _ _).1 (strict i) f settled fi

end Ockhamist.Canonical

