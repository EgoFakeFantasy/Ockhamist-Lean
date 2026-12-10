import Ockhamist.Appends

namespace Ockhamist.Address
open Foundation
universe u
variable {R : Rules.{u}}

structure Blocks (R : Rules.{u}) where
  frame : Addr R → Tree.{u}
  inhabited : ∀ a, Nonempty (frame a).Moment
  exit : ∀ a e, R.legal a.val e → (frame a).Hist
  higher : ∀ (a : Addr R) e, R.legal a.val e → Beyond R.lt a.val e

variable {B : Blocks R}

inductive Pt (B : Blocks R) : Type u where
  | pt (a : Addr R) : (B.frame a).Moment → Pt B

def Pt.addr : Pt B → Addr R | .pt a _ => a

inductive Rel (B : Blocks R) : Pt B → Pt B → Prop where
  | loc {a x y} : (B.frame a).lt x y → Rel B (.pt a x) (.pt a y)
  | hop {a b e x y} (n : Next a b e) (hx : (B.exit a e n.legal).val x) : Rel B (.pt a x) (.pt b y)

def Comparable (x y : Pt B) := x=y ∨ Rel B x y ∨ Rel B y x

theorem invert {x y : Pt B} : Comparable x y → Comparable y x := by
  rintro (rfl|h|h)
  · exact .inl rfl
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem cmp_frame {a : Addr R} {x y : (B.frame a).Moment} :
    Comparable (.pt a x) (.pt a y) ↔ (x=y ∨ (B.frame a).lt x y ∨ (B.frame a).lt y x) := by
  constructor
  · rintro (eq|h|h)
    · cases eq; exact .inl rfl
    · cases h with
      | loc g => exact .inr (.inl g)
      | hop n _ => exact (n.proper rfl).elim
    · cases h with
      | loc g => exact .inr (.inr g)
      | hop n _ => exact (n.proper rfl).elim
  · rintro (rfl|h|h)
    · exact .inl rfl
    · exact .inr (.inl (.loc h))
    · exact .inr (.inr (.loc h))

theorem rel_ir (x : Pt B) : ¬ Rel B x x := by
  intro e; cases x; cases e with
  | loc h => exact (B.frame _).irrefl _ h
  | hop n _ => exact (n.proper rfl).elim

theorem rel_tr {p q r : Pt B} (h : Rel B p q) (k : Rel B q r) : Rel B p r := by
  cases h with
  | loc a => cases k with
    | loc b => exact .loc ((B.frame _).trans a b)
    | hop n hx => exact .hop n (ancestor_mem _ a hx)
  | hop n hx => cases k with
    | loc _ => exact .hop n hx
    | hop next _ => exact .hop (n.lift next.prefix) hx

theorem rel_past {p q r : Pt B} (h : Rel B p r) (k : Rel B q r) : Comparable p q := by
  cases h with
  | loc a => cases k with
    | loc b => exact cmp_frame.2 ((B.frame _).pastLinear a b)
    | hop n hx => exact .inr (.inr (.hop n hx))
  | hop a hx => cases k with
    | loc _ => exact .inr (.inl (.hop a hx))
    | hop b hy =>
      rcases compare_previous a b with ⟨d,e⟩|n|n
      · cases d; cases e; exact cmp_frame.2 ((B.exit _ _ a.legal).property.1 hx hy)
      · exact .inr (.inl (.hop n hx))
      · exact .inr (.inr (.hop n hy))

theorem rel_prefix {p q : Pt B} (h : Rel B p q) : Prefix p.addr q.addr := by
  cases h with | loc _ => exact Prefix.refl _ | hop n _ => exact n.prefix

theorem restrict_hop {a b : Addr R} {e} (n : Next a b e) (x : (B.frame a).Moment) (y : (B.frame b).Moment) :
    Comparable (.pt a x) (.pt b y) ↔ (B.exit a e n.legal).val x := by
  constructor
  · rintro (eq|h|h)
    · cases eq; exact (n.proper rfl).elim
    · cases h with
      | loc _ => exact (n.proper rfl).elim
      | hop m hx => have k := m.unique n; cases k; exact hx
    · exact (n.proper (n.prefix.antisymm (rel_prefix h))).elim
  · exact fun h => .inr (.inl (.hop n h))

def Weak (x y : Pt B) := x=y ∨ Rel B x y

theorem weakTr {x y z : Pt B} (xy : Weak x y) (yz : Weak y z) : Weak x z := by
  rcases xy with rfl|a; exact yz
  rcases yz with rfl|b; exact .inr a; exact .inr (rel_tr a b)

theorem inRoot (p : Pt B) : ∃ x, Weak (.pt (root R) x) p := by
  classical
  cases p with
  | pt a y =>
    by_cases same : root R = a
    · subst a; exact ⟨y,.inl rfl⟩
    · obtain ⟨e,n⟩ := first_new (root_prefix a) same
      obtain ⟨x,hx⟩ := Attachment.hist_nonempty (B.inhabited _) (B.exit _ e n.legal)
      exact ⟨x,.inr (.hop n hx)⟩

def Blocks.tree (B : Blocks R) : Tree where
  Moment := Pt B
  lt := Rel B
  irrefl := rel_ir
  trans := rel_tr
  pastLinear := rel_past
  commonPast p q := by
    obtain ⟨x,xp⟩ := inRoot p; obtain ⟨y,yq⟩ := inRoot q
    obtain ⟨r,rx,ry⟩ := (B.frame (root R)).commonPast x y
    have lift {x y : (B.frame (root R)).Moment} (h : x=y ∨ (B.frame (root R)).lt x y) :
        Weak (.pt (root R) x) (.pt (root R) y) :=
      h.elim (fun e => .inl (congrArg (Pt.pt _) e)) (fun e => .inr (.loc e))
    exact ⟨.pt _ r,weakTr (lift rx) xp,weakTr (lift ry) yq⟩

end Ockhamist.Address

