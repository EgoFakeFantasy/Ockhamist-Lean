import Std

/-! The original finite language, strict temporal operators, and genuine histories. -/
namespace Ockhamist
universe u

inductive Form where
  | atom : Nat → Form
  | bot : Form
  | neg : Form → Form
  | conj : Form → Form → Form
  | future : Form → Form
  | past : Form → Form
  | dia : Form → Form
deriving Repr, DecidableEq, Inhabited

def Form.disj (a b : Form) : Form := .neg (.conj (.neg a) (.neg b))
def Form.anyTime (a : Form) : Form := (Form.past a).disj (a.disj (.future a))
def Form.guard (χ α : Form) : Form := .dia (.future (.conj χ α))

structure Tree where
  Moment : Type u
  lt : Moment → Moment → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  commonPast : ∀ x y, ∃ z, (z = x ∨ lt z x) ∧ (z = y ∨ lt z y)
  pastLinear : ∀ {x y z}, lt x z → lt y z → x = y ∨ lt x y ∨ lt y x

def Tree.Chain (T : Tree) (h : T.Moment → Prop) : Prop :=
  ∀ ⦃x y⦄, h x → h y → x = y ∨ T.lt x y ∨ T.lt y x

def Tree.MaxChain (T : Tree) (h : T.Moment → Prop) : Prop :=
  T.Chain h ∧ ∀ k, T.Chain k → (∀ x, h x → k x) → ∀ x, k x → h x

/-- Extensional mathematical histories, not a client-provided index type. -/
def Tree.Hist (T : Tree) := {h : T.Moment → Prop // T.MaxChain h}

structure Model where
  tree : Tree.{u}
  val : Nat → tree.Moment → Prop
  allowed : tree.Hist → Prop
  covering : ∀ x, ∃ h, allowed h ∧ h.val x

/-- A legal bundle is full precisely when it omits no actual maximal chain. -/
def Model.Full (M : Model) := ∀ h : M.tree.Hist, M.allowed h

structure Occ (M : Model) where
  x : M.tree.Moment
  h : M.tree.Hist
  allowed : M.allowed h
  through : h.val x

def Occ.sameMoment {M : Model} (p q : Occ M) : Prop := p.x = q.x
def Occ.later {M : Model} (p q : Occ M) : Prop := p.h = q.h ∧ M.tree.lt p.x q.x
def Holds (M : Model) : Form → Occ M → Prop
  | .atom a, p => M.val a p.x
  | .bot, _ => False
  | .neg a, p => ¬ Holds M a p
  | .conj a b, p => Holds M a p ∧ Holds M b p
  | .future a, p => ∃ q, p.later q ∧ Holds M a q
  | .past a, p => ∃ q, q.later p ∧ Holds M a q
  | .dia a, p => ∃ q, p.sameMoment q ∧ Holds M a q

def SameType {M : Model} (p q : Occ M) : Prop :=
  ∀ a : Form, Holds M a p ↔ Holds M a q

def FullValid.{v} (a : Form) : Prop :=
  ∀ (M : Model.{v}), M.Full → ∀ p, Holds M a p

theorem dia_settled {M : Model} {p q : Occ M} (e : p.sameMoment q) (a : Form) :
    Holds M (.dia a) p ↔ Holds M (.dia a) q := by
  constructor
  · rintro ⟨r, hr, ha⟩
    exact ⟨r, e.symm.trans hr, ha⟩
  · rintro ⟨r, hr, ha⟩
    exact ⟨r, e.trans hr, ha⟩

theorem anyTime_iff {M : Model} {p : Occ M} (a : Form) :
    Holds M (.anyTime a) p ↔ ∃ q : Occ M, p.h = q.h ∧ Holds M a q := by
  classical
  simp only [Form.anyTime, Form.disj, Holds, not_and, Classical.not_not]
  constructor
  · intro H
    by_cases past : ∃ q : Occ M, q.later p ∧ Holds M a q
    · obtain ⟨q, ⟨eq, _⟩, hq⟩ := past
      exact ⟨q, eq.symm, hq⟩
    · by_cases now : Holds M a p
      · exact ⟨p, rfl, now⟩
      · obtain ⟨q, ⟨eq, _⟩, hq⟩ := H past now
        exact ⟨q, eq, hq⟩
  · rintro ⟨q, eq, hq⟩ hPast hNow
    have hy : p.h.val q.x := eq.symm ▸ q.through
    rcases p.h.property.1 p.through hy with xy | xy | yx
    · have pp : p = q := by cases p; cases q; cases xy; cases eq; rfl
      exact (hNow (pp ▸ hq)).elim
    · exact ⟨q, ⟨eq, xy⟩, hq⟩
    · exact (hPast ⟨q, ⟨eq.symm, yx⟩, hq⟩).elim

theorem anyTime_history_constant {M : Model} {p q : Occ M} (e : p.h = q.h) (a : Form) :
    Holds M (.anyTime a) p ↔ Holds M (.anyTime a) q := by
  rw [anyTime_iff, anyTime_iff]
  constructor
  · rintro ⟨r, h, hr⟩; exact ⟨r, e.symm.trans h, hr⟩
  · rintro ⟨r, h, hr⟩; exact ⟨r, e.trans h, hr⟩

end Ockhamist

