import Ockhamist.SourceZero

/-! Mark Reynolds, "An Axiomatization of Prior's Ockhamist Logic of
Historical Necessity", Advances in Modal Logic 4 (2003), §§3,5.
The primitive connectives here are definitional Boolean duals of his.
No general substitution rule and no necessitation from hypotheses. -/
namespace Ockhamist.Reynolds

inductive Pattern where | var : Nat → Pattern | bot | neg : Pattern → Pattern | and : Pattern → Pattern → Pattern

def Pattern.subst (σ : Nat → Form) : Pattern → Form
  | .var i => σ i | .bot => .bot | .neg p => .neg (p.subst σ) | .and p q => .conj (p.subst σ) (q.subst σ)

def Pattern.eval (v : Nat → Prop) : Pattern → Prop
  | .var i => v i | .bot => False | .neg p => ¬ p.eval v | .and p q => p.eval v ∧ q.eval v

inductive TimeDir where | forward | back

def TimeDir.d : TimeDir → Domain | .forward => .f | .back => .p
def TimeDir.flip : TimeDir → TimeDir | .forward => .back | .back => .forward
def TimeDir.box (v : TimeDir) := Form.boxD v.d
def TimeDir.dia (v : TimeDir) := v.d.modal

inductive Base : Form → Prop where
  | taut (b : Pattern) (inst : Nat → Form) (h : ∀ v, b.eval v) : Base (b.subst inst)
  | l1 (v : TimeDir) (a b : Form) : Base ((v.box (a.imp b)).imp ((v.box a).imp (v.box b)))
  /-- Original display L2 is future transitivity. -/
  | l2 (a : Form) : Base ((Form.boxD .f a).imp (Form.boxD .f (Form.boxD .f a)))
  | l3 (v : TimeDir) (a : Form) : Base (a.imp (v.box (v.flip.dia a)))
  | l4 (v : TimeDir) (a b : Form) : Base ((Form.conj (v.dia a) (v.dia b)).imp
      ((v.dia (.conj a b)).disj ((v.dia (.conj a (v.dia b))).disj (v.dia (.conj b (v.dia a))))))
  | bk (a b : Form) : Base ((Form.boxD .c (a.imp b)).imp ((Form.boxD .c a).imp (Form.boxD .c b)))
  | bt (a : Form) : Base ((Form.boxD .c a).imp a)
  | be (a : Form) : Base ((Form.dia a).imp (Form.boxD .c (.dia a)))
  | hn (a : Form) : Base ((Form.past a).imp (Form.boxD .c (.past (.dia a))))
  | mb : Base ((Form.boxD .f .bot).imp (Form.boxD .c (Form.boxD .f .bot)))
  | anf (n : Nat) : Base ((Form.atom n).imp (Form.boxD .c (.atom n)))

def mentions (n : Nat) : Form → Prop
  | .atom k => k = n | .bot => False
  | .neg a | .future a | .past a | .dia a => mentions n a
  | .conj a b => mentions n a ∨ mentions n b

inductive Derives (withLC : Bool) : Form → Prop where
  | basic {a} : Base a → Derives withLC a
  | lc (h : withLC = true) (c : Cycle) : Derives withLC c.schema
  | mp {a b} : Derives withLC a → Derives withLC (a.imp b) → Derives withLC b
  | gen (d : Domain) {a} : Derives withLC a → Derives withLC (Form.boxD d a)
  | irr (n : Nat) {a} : (¬ mentions n a) →
      Derives withLC ((Form.conj (.atom n) (Form.boxD .p (.neg (.atom n)))).imp a) →
      Derives withLC a

abbrev R := Derives true
abbrev B := Derives false

def andIntroPattern : Pattern := .neg (.and (.var 0) (.neg (.neg (.and (.var 1) (.neg (.and (.var 0) (.var 1)))))))

theorem andIntro {L a b} (h : Derives L a) (k : Derives L b) : Derives L (.conj a b) := by
  let inst : Nat → Form := fun n => if n = 0 then a else b
  have taut : ∀ v, andIntroPattern.eval v := by
    intro v
    change ¬ (v 0 ∧ ¬ (¬ (v 1 ∧ ¬ (v 0 ∧ v 1))))
    rintro ⟨v0,nn⟩
    exact nn (fun x => x.2 ⟨v0,x.1⟩)
  have schema : Derives L (a.imp (b.imp (.conj a b))) :=
    Derives.basic (Base.taut andIntroPattern inst taut)
  exact .mp k (.mp h schema)

def Hle (a : Form) : Form := .conj a (Form.boxD .p a)
def glob (a : Form) : Form := Hle (Form.boxD .c (Form.gle (Form.boxD .c a)))

theorem glob_derivable {L a} (h : Derives L a) : Derives L (glob a) := by
  have c : Derives L (Form.boxD .c a) := .gen .c h
  have cf : Derives L ((Form.boxD .c a).gle) := andIntro c (.gen .f c)
  have d : Derives L (Form.boxD .c ((Form.boxD .c a).gle)) := .gen .c cf
  exact andIntro d (.gen .p d)

theorem holds_hle {M : Model} (p : Occ M) (a : Form) :
    Holds M (Hle a) p ↔ ∀ q, q.nonEarlier p → Holds M a q := by
  change (Holds M a p ∧ Holds M (Form.boxD .p a) p) ↔ _
  rw [holds_boxD]
  exact ⟨fun h q pq => pq.elim (fun e => e ▸ h.1) (h.2 q),fun f => ⟨f p (Or.inl rfl),fun q pq => f q (Or.inr pq)⟩⟩

theorem glob_spec {M : Model} (p : Occ M) (a : Form) :
    Holds M (glob a) p ↔ ∀ q : Occ M, Holds M a q := by
  unfold glob
  rw [holds_hle]
  constructor
  · intro h q
    obtain ⟨x,y,xp,xy,yq⟩ := common_past_route p q
    have all := (holds_boxD x .c _).1 (h x xp) y xy
    exact (holds_boxD q .c _).1 ((holds_gle y _).1 all q yq) q rfl
  · intro h x _
    exact (holds_boxD x .c _).2 (fun y _ => (holds_gle y _).2 (fun z _ =>
      (holds_boxD z .c _).2 (fun r _ => h r)))

end Ockhamist.Reynolds

