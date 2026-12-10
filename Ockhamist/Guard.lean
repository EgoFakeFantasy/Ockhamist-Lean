import Ockhamist.Semantics

/-! FI291.1. The source interfaces below are obligations (GS284.10–11,
    CC288.1–2), not axioms or consequences of arbitrary bundles. -/
namespace Ockhamist
set_option linter.checkUnivs false
universe u v w

structure Spectrum (M : Model.{u}) where
  Node : Type v
  Component : Type w
  lt : Node → Node → Prop
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  irrefl : ∀ a, ¬ lt a a
  node : M.tree.Moment → Node
  component : M.tree.Hist → Component
  time_mono : ∀ {p q : Occ M}, p.later q →
    node p.x = node q.x ∨ lt (node p.x) (node q.x)
  /-- Components contain all earlier condensation nodes along their branch. -/
  ancestor : ∀ (p : Occ M) D, lt D (node p.x) →
    ∃ q : Occ M, node q.x = D ∧ component q.h = component p.h
  /-- Same-component strict order forces genuine future access to that type.
      No assumption that p and q are on the very same actual history. -/
  order_image : ∀ (p q : Occ M), component p.h = component q.h →
    lt (node p.x) (node q.x) → ∃ r : Occ M, p.later r ∧ SameType r q

/-- At a fixed cyclic node, GS284's complete initial kernel at any colour and
    the exact C and F images imply this representation contract. -/
def KernelAccess {M : Model} (S : Spectrum M) (D : S.Node) : Prop :=
  ∀ (p t : Occ M), S.node p.x = D → S.node t.x = D →
    ∃ k r : Occ M, p.sameMoment k ∧ k.later r ∧
      S.component r.h = S.component t.h ∧ SameType r t

def Incident {M : Model} (S : Spectrum M) (D : S.Node) (i : S.Component) : Prop :=
  ∃ p : Occ M, S.node p.x = D ∧ S.component p.h = i

def Slice {M : Model} (S : Spectrum M) (D : S.Node) (i : S.Component)
    (α : Form) : Prop :=
  ∃ p : Occ M, S.node p.x = D ∧ S.component p.h = i ∧ Holds M α p

def Defect {M : Model} (S : Spectrum M) (D : S.Node) (α : Form) (i : S.Component) :=
  Slice S D i α ∧ Slice S D i (.neg (.future α))

/-- Same finite original formula at every occurrence over D; false above D.
    Outside the future cone its truth is immaterial. -/
def ExactGuard {M : Model} (S : Spectrum M) (D : S.Node) (a : Form) : Prop :=
  (∀ ⦃p q : Occ M⦄, p.sameMoment q → (Holds M a p ↔ Holds M a q)) ∧
  (∀ p : Occ M, S.node p.x = D → Holds M a p) ∧
  (∀ p : Occ M, S.lt D (S.node p.x) → ¬ Holds M a p)

theorem defect_block_guard {M : Model} (S : Spectrum M) (D : S.Node)
    (kernel : KernelAccess S D) (α χ : Form) (V : S.Component → Prop)
    (defines : ∀ p : Occ M, Holds M χ p ↔ V (S.component p.h))
    (hit : ∃ i, V i ∧ Incident S D i)
    (bad : ∀ i, V i → Incident S D i → Defect S D α i) :
    ExactGuard S D (.guard χ α) := by
  refine ⟨fun {_ _} e => dia_settled e _, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, incid⟩ := hit
    obtain ⟨t, td, ti, ta⟩ := (bad i hi incid).1
    obtain ⟨k, r, pk, kr, ri, rt⟩ := kernel p t hp td
    exact ⟨k, pk, r, kr, (defines r).2 ((ri.trans ti) ▸ hi), (rt α).2 ta⟩
  · intro p hp h
    obtain ⟨k, pk, r, kr, rv, ra⟩ := h
    have hk : S.lt D (S.node k.x) := pk ▸ hp
    have cmp : S.component k.h = S.component r.h := congrArg S.component kr.1
    have inc : Incident S D (S.component r.h) := by
      obtain ⟨a, ad, ai⟩ := S.ancestor k D hk
      exact ⟨a, ad, ai.trans cmp⟩
    obtain ⟨v, vd, vi, vf⟩ := (bad _ ((defines r).1 rv) inc).2
    have nr : S.lt D (S.node r.x) := by
      rcases S.time_mono kr with hEq | hLt
      · exact hEq ▸ hk
      · exact S.trans hk hLt
    obtain ⟨s, vs, sr⟩ := S.order_image v r vi (vd ▸ nr)
    exact vf ⟨s, vs, (sr α).2 ra⟩

end Ockhamist

