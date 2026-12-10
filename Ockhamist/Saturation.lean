import Ockhamist.Semantics

/-! Exact simultaneous F/P/C type images, proved from finite type saturation.
    No topology, FI, kernel, or global representation is assumed here. -/
namespace Ockhamist

inductive Domain where | f | p | c

def Domain.modal : Domain → Form → Form
  | .f => Form.future
  | .p => Form.past
  | .c => Form.dia

def Domain.reach {M : Model} (d : Domain) (x y : Occ M) : Prop :=
  match d with
  | .f => x.later y
  | .p => y.later x
  | .c => x.sameMoment y

theorem Domain.holds_modal {M : Model} (d : Domain) (x : Occ M) (a : Form) :
    Holds M (d.modal a) x ↔ ∃ y, d.reach x y ∧ Holds M a y := by
  cases d <;> exact Iff.rfl

def Form.allOf : List Form → Form
  | [] => .neg .bot
  | a :: as => .conj a (allOf as)

theorem holds_allOf {M : Model} (L : List Form) (p : Occ M) :
    Holds M (Form.allOf L) p ↔ ∀ a ∈ L, Holds M a p := by
  induction L with
  | nil => simp [Form.allOf, Holds]
  | cons a L ih => simp [Form.allOf, Holds, ih]

/-- Same unparameterized original-language types as the manuscript. The
    *domain* is the actual F/P/C neighbourhood of the fixed occurrence. -/
def DomainSaturated (M : Model) := ∀ (d : Domain) (p : Occ M) (Γ : Form → Prop),
  (∀ L : List Form, (∀ a ∈ L, Γ a) →
    ∃ q, d.reach p q ∧ ∀ a ∈ L, Holds M a q) →
  ∃ q, d.reach p q ∧ ∀ a, Γ a → Holds M a q

def Theory (M : Model) := {t : Form → Prop // ∃ p : Occ M, ∀ a, t a ↔ Holds M a p}

def theory {M : Model} (p : Occ M) : Theory M :=
  ⟨fun a => Holds M a p, p, fun _ => Iff.rfl⟩

theorem theory_eq_iff {M : Model} (p q : Occ M) : theory p = theory q ↔ SameType p q := by
  constructor
  · intro h a
    exact Iff.of_eq (congrArg (fun t : Theory M => t.val a) h)
  · intro h
    exact Subtype.ext (funext fun a => propext (h a))

theorem theory_ext_of_imp {M : Model} (p q : Occ M)
    (h : ∀ a, Holds M a p → Holds M a q) : SameType p q := by
  intro a
  constructor
  · exact h a
  · intro qa
    exact Classical.byContradiction (fun notPA => h (.neg a) notPA qa)

def TypeRel {M : Model} (d : Domain) (s t : Theory M) :=
  ∀ a, t.val a → s.val (d.modal a)

/-- GS284 exact image: all finite type tests co-realize with ONE actual witness.
    Closure under finite conjunction and negation is used explicitly. -/
theorem exact_image {M : Model} (sat : DomainSaturated M) (d : Domain)
    (p : Occ M) (t : Theory M) :
    TypeRel d (theory p) t ↔ ∃ q : Occ M, d.reach p q ∧ theory q = t := by
  obtain ⟨r, hr⟩ := t.property
  have et : theory r = t := Subtype.ext (funext fun a => propext (hr a).symm)
  subst t
  constructor
  · intro poss
    have fin (L : List Form) (incl : ∀ a ∈ L, Holds M a r) :
        ∃ q, d.reach p q ∧ ∀ a ∈ L, Holds M a q := by
      obtain ⟨q,hq,qa⟩ := (d.holds_modal p _).1 (poss (Form.allOf L) ((holds_allOf L r).2 incl))
      exact ⟨q,hq,(holds_allOf L q).1 qa⟩
    obtain ⟨q,hq,allq⟩ := sat d p (fun a => Holds M a r) fin
    exact ⟨q,hq,((theory_eq_iff r q).2 (theory_ext_of_imp r q allq)).symm⟩
  · rintro ⟨q,hq,eq⟩ a ha
    exact (d.holds_modal p a).2 ⟨q,hq,((theory_eq_iff q r).1 eq a).2 ha⟩

theorem typeRel_future_past {M : Model} (sat : DomainSaturated M) (s t : Theory M) :
    TypeRel .f s t ↔ TypeRel .p t s := by
  obtain ⟨p, hp⟩ := s.property
  obtain ⟨q, hq⟩ := t.property
  have hs : theory p = s := Subtype.ext (funext fun a => propext (hp a).symm)
  have ht : theory q = t := Subtype.ext (funext fun a => propext (hq a).symm)
  subst s; subst t
  constructor
  · intro h
    obtain ⟨r, pr, er⟩ := (exact_image sat .f p _).1 h
    rw [← er]
    exact (exact_image sat .p r _).2 ⟨p,pr,rfl⟩
  · intro h
    obtain ⟨r, rq, er⟩ := (exact_image sat .p q _).1 h
    rw [← er]
    exact (exact_image sat .f r _).2 ⟨q,rq,rfl⟩

/-- Every strict predecessor of a moment on an actual maximal history belongs
    to that history. Crucially this is derived, not a stipulated axiom. -/
theorem ancestor_mem {T : Tree} (h : T.Hist) {x y : T.Moment}
    (xy : T.lt x y) (hy : h.val y) : h.val x := by
  have cmp (z) (hz : h.val z) : x = z ∨ T.lt x z ∨ T.lt z x := by
    rcases h.property.1 hz hy with eq | zy | yz
    · exact Or.inr (Or.inl (eq.symm ▸ xy))
    · exact T.pastLinear xy zy
    · exact Or.inr (Or.inl (T.trans xy yz))
  let k : T.Moment → Prop := fun z => h.val z ∨ z = x
  have ch : T.Chain k := by
    intro a b ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact h.property.1 ha hb
    · rcases cmp a ha with eq | xa | ax
      · exact Or.inl eq.symm
      · exact Or.inr (Or.inr xa)
      · exact Or.inr (Or.inl ax)
    · exact cmp b hb
    · exact Or.inl rfl
  exact h.property.2 k ch (fun _ hh => Or.inl hh) x (Or.inr rfl)

/-- Accessibility envelope for R103's global modality, derived from
    common past and actual maximality even when the bundle is not full. -/
theorem common_past_route {M : Model} (p q : Occ M) :
    ∃ a b : Occ M, (a = p ∨ a.later p) ∧ a.sameMoment b ∧ (b = q ∨ b.later q) := by
  obtain ⟨x,hp,hq⟩ := M.tree.commonPast p.x q.x
  have hit (r : Occ M) (hr : x = r.x ∨ M.tree.lt x r.x) : r.h.val x :=
    hr.elim (fun e => e.symm ▸ r.through) (fun lt => ancestor_mem r.h lt r.through)
  let a : Occ M := ⟨x,p.h,p.allowed,hit p hp⟩
  let b : Occ M := ⟨x,q.h,q.allowed,hit q hq⟩
  refine ⟨a,b,?_,rfl,?_⟩
  · rcases hp with e | lt
    · left; cases p; cases e; rfl
    · exact Or.inr ⟨rfl,lt⟩
  · rcases hq with e | lt
    · left; cases q; cases e; rfl
    · exact Or.inr ⟨rfl,lt⟩

end Ockhamist

