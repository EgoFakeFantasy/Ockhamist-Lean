import Ockhamist.Initial

namespace Ockhamist.Cut
open Canonical
universe u
variable {T : Tree.{u}}

structure Anchors (T : Tree) where
  picked : T.Moment → Prop
  chain : T.Chain picked
  ne : ∃ a, picked a

namespace Anchors
variable (A : Anchors T)
def up (x : T.Moment) := ∃ a, A.picked a ∧ (a=x ∨ T.lt a x)
def commonPre (x : T.Moment) := ∀ a, A.picked a → T.lt x a

theorem picked_up {a} (p : A.picked a) : A.up a := ⟨a,p,Or.inl rfl⟩
theorem upward {x y} (h : A.up x) (xy : T.lt x y) : A.up y := by
  obtain ⟨a,pa,rfl|ax⟩ := h
  · exact ⟨_,pa,.inr xy⟩
  · exact ⟨a,pa,.inr (T.trans ax xy)⟩

theorem before_all {x y} (p : A.commonPre x) (yup : A.up y) : T.lt x y := by
  obtain ⟨a,pa,rfl|ay⟩ := yup
  · exact p _ pa
  · exact T.trans (p _ pa) ay

theorem separated {x} (p : A.commonPre x) : ¬ A.up x := fun yes => T.irrefl x (A.before_all p yes)

theorem outside_before {x y} (xy : T.lt x y) (hy : A.up y) (out : ¬ A.up x) : A.commonPre x := by
  have prior (a : T.Moment) (pa : A.picked a) (ay : T.lt a y) : T.lt x a := by
    rcases T.pastLinear xy ay with eq|xa|ax
    · exact (out (eq ▸ A.picked_up pa)).elim
    · exact xa
    · exact (out (A.upward (A.picked_up pa) ax)).elim
  obtain ⟨b,pb,rfl|by'⟩ := hy
  · intro a pa; rcases A.chain pa pb with rfl|ab|ba
    · exact xy
    · exact prior _ pa ab
    · exact T.trans xy ba
  · have xb := prior _ pb by'
    intro a pa; rcases A.chain pa pb with rfl|ab|ba
    · exact xb
    · exact prior _ pa (T.trans ab by')
    · exact T.trans xb ba

def point := {x : T.Moment // A.up x}

def frame : Tree where
  Moment := A.point
  lt x y := T.lt x.val y.val
  irrefl x := T.irrefl x.val
  trans := T.trans
  pastLinear := fun {x y z} xy yz => (T.pastLinear xy yz).imp Subtype.ext id
  commonPast x y := by
    obtain ⟨a,pa,ax⟩ := x.property
    obtain ⟨b,pb,by'⟩ := y.property
    have weak {c d e : T.Moment} (cd : T.lt c d) (de : d=e ∨ T.lt d e) : T.lt c e :=
      de.elim (fun q => q ▸ cd) (T.trans cd)
    rcases A.chain pa pb with rfl|ab|ba
    · exact ⟨⟨a,A.picked_up pa⟩,ax.imp Subtype.ext id,by'.imp Subtype.ext id⟩
    · exact ⟨⟨a,A.picked_up pa⟩,ax.imp Subtype.ext id,.inr (weak ab by')⟩
    · exact ⟨⟨b,A.picked_up pb⟩,.inr (weak ba ax),by'.imp Subtype.ext id⟩

theorem nonempty : Nonempty A.frame.Moment := by
  obtain ⟨x,h⟩ := A.ne; exact ⟨⟨x,A.picked_up h⟩⟩

def Touch (h : T.Hist) := ∃ x : A.point, h.val x.val

theorem prefix_in (h : T.Hist) (ht : A.Touch h) {x} (pre : A.commonPre x) : h.val x := by
  obtain ⟨v,hv⟩ := ht; exact ancestor_mem h (A.before_all pre v.property) hv

theorem touched_outside (h : T.Hist) (ht : A.Touch h) {x} (hx : h.val x) (no : ¬ A.up x) :
    A.commonPre x := by
  obtain ⟨v,hv⟩ := ht
  rcases h.property.1 hx hv with eq|l|r
  · exact (no (eq ▸ v.property)).elim
  · exact A.outside_before l v.property no
  · exact (no (A.upward v.property r)).elim

def restrict (h : T.Hist) (ht : A.Touch h) : A.frame.Hist := by
  refine ⟨fun x => h.val x.val,trace_is_max⟩
where
  trace_is_max : A.frame.MaxChain (fun x => h.val x.val) := by
    apply Address.max_from_comp
    · intro x y hx hy; exact (h.property.1 hx hy).imp Subtype.ext id
    · intro x comp
      apply FO.maximal_comparable h x.val
      intro y hy
      classical
      by_cases up : A.up y
      · have c := comp ⟨y,up⟩ hy
        exact c.imp (congrArg Subtype.val) id
      · exact .inr (.inr (A.before_all (A.touched_outside h ht hy up) x.property))

def lifted (k : A.frame.Hist) (x : T.Moment) :=
  A.commonPre x ∨ ∃ hx : A.up x, k.val ⟨x,hx⟩

theorem lift_max (k : A.frame.Hist) : T.MaxChain (A.lifted k) := by
  obtain ⟨v,kv⟩ := Attachment.hist_nonempty A.nonempty k
  obtain ⟨a,pa⟩ := A.ne
  apply Address.max_from_comp
  · intro x y hx hy
    rcases hx with pre|⟨xup,xk⟩ <;> rcases hy with pry|⟨yup,yk⟩
    · exact T.pastLinear (pre a pa) (pry a pa)
    · exact .inr (.inl (A.before_all pre yup))
    · exact .inr (.inr (A.before_all pry xup))
    · exact (k.property.1 xk yk).imp (congrArg Subtype.val) id
  · intro x all
    classical
    by_cases up : A.up x
    · apply Or.inr; refine ⟨up,FO.maximal_comparable k ⟨x,up⟩ ?_⟩
      intro y hy
      exact (all _ (.inr ⟨y.property,hy⟩)).imp Subtype.ext id
    · rcases all v.val (.inr ⟨v.property,kv⟩) with eq|xy|yx
      · exact (up (eq ▸ v.property)).elim
      · exact .inl (A.outside_before xy v.property up)
      · exact (up (A.upward v.property yx)).elim

def liftHist (k : A.frame.Hist) : T.Hist := ⟨A.lifted k,A.lift_max k⟩

theorem lift_at (k : A.frame.Hist) (x : A.point) : (A.liftHist k).val x.val ↔ k.val x := by
  constructor
  · rintro (pre|⟨_,yes⟩); exact (A.separated pre x.property).elim; exact yes
  · exact fun yes => Or.inr ⟨x.property,yes⟩

theorem lift_touch (k : A.frame.Hist) : A.Touch (A.liftHist k) := by
  obtain ⟨v,kv⟩ := Attachment.hist_nonempty A.nonempty k; exact ⟨v,(A.lift_at k v).2 kv⟩

theorem lift_restrict (h : T.Hist) (ht : A.Touch h) : A.liftHist (A.restrict h ht) = h := by
  apply Attachment.hist_eq_of_sub; intro x yes
  rcases yes with pre|⟨_,h⟩
  · exact A.prefix_in h ht pre
  · exact h

theorem restrict_lift (k : A.frame.Hist) : A.restrict (A.liftHist k) (A.lift_touch k) = k :=
  Subtype.ext (funext (fun x => propext (A.lift_at k x)))

end Anchors
end Ockhamist.Cut

