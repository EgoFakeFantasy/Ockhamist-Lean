import Ockhamist.LCsound

namespace Ockhamist.Reynolds
universe u
variable {M : Model.{u}}

theorem pattern_truth (p : Occ M) (b : Pattern) (σ : Nat → Form) :
    Holds M (b.subst σ) p ↔ b.eval (fun i=>Holds M (σ i) p) := by
  induction b with
  | var n => exact Iff.rfl
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr ih
  | and _ _ a b => exact and_congr a b

theorem normal_sound (d : Domain) (p : Occ M) (a b : Form) :
    Holds M ((Form.boxD d (a.imp b)).imp ((Form.boxD d a).imp (Form.boxD d b))) p := by
  refine (holds_imp _ _ _).2 (fun gen => (holds_imp _ _ _).2 (fun all => (holds_boxD _ _ _).2 ?_))
  intro q pq; exact (holds_imp _ _ _).1 ((holds_boxD _ _ _).1 gen q pq) ((holds_boxD _ _ _).1 all q pq)

theorem flip_reach (v : TimeDir) {p q : Occ M} (rel : v.d.reach p q) : v.flip.d.reach q p := by
  cases v <;> exact rel

theorem branch_cmp (v : TimeDir) {p q r : Occ M} (pq : v.d.reach p q) (pr : v.d.reach p r) :
    q=r ∨ v.d.reach q r ∨ v.d.reach r q := by
  cases v with
  | forward => exact (temporalRegion_eq q r).2 (pq.1.symm.trans pr.1)
  | back =>
    rcases (temporalRegion_eq q r).2 (pq.1.trans pr.1.symm) with eq|qr|rq
    · exact Or.inl eq
    · exact Or.inr (Or.inr qr)
    · exact Or.inr (Or.inl rq)

theorem linear_sound (v : TimeDir) (a b : Form) (p : Occ M) :
    Holds M ((Form.conj (v.dia a) (v.dia b)).imp ((v.dia (.conj a b)).disj
       ((v.dia (.conj a (v.dia b))).disj (v.dia (.conj b (v.dia a)))))) p := by
  apply (holds_imp _ _ _).2
  rintro ⟨u,w⟩
  obtain ⟨q,pq,qa⟩ := (v.d.holds_modal _ _).1 u
  obtain ⟨r,pr,rb⟩ := (v.d.holds_modal _ _).1 w
  apply (holds_disj _ _ _).2
  rcases branch_cmp v pq pr with rfl|qr|rq
  · exact .inl ((v.d.holds_modal _ _).2 ⟨_,pq,qa,rb⟩)
  · exact .inr ((holds_disj _ _ _).2 (.inl ((v.d.holds_modal _ _).2 ⟨q,pq,qa,(v.d.holds_modal _ _).2 ⟨r,qr,rb⟩⟩)))
  · exact .inr ((holds_disj _ _ _).2 (.inr ((v.d.holds_modal _ _).2 ⟨r,pr,rb,(v.d.holds_modal _ _).2 ⟨q,rq,qa⟩⟩)))

theorem terminal_uniform (p q : Occ M) (xy : p.sameMoment q) (endp : Holds M (Form.boxD .f .bot) p) :
    Holds M (Form.boxD .f .bot) q := by
  apply (holds_boxD _ _ _).2
  intro t qt
  have xt : M.tree.lt p.x t.x := xy ▸ qt.2
  have ht : p.h.val t.x := FO.maximal_comparable p.h t.x (by
    intro z hz
    rcases p.h.property.1 hz p.through with eq|zx|xz
    · exact .inr (.inr (eq ▸ xt))
    · exact .inr (.inr (M.tree.trans zx xt))
    · let r : Occ M := ⟨z,p.h,p.allowed,hz⟩
      exact ((holds_boxD _ _ _).1 endp r (show p.later r from ⟨rfl,xz⟩) : False).elim)
  let v : Occ M := ⟨t.x,p.h,p.allowed,ht⟩
  exact (holds_boxD _ _ _).1 endp v (show p.later v from ⟨rfl,xt⟩)

theorem base_valid {f : Form} (ax : Base f) (p : Occ M) : Holds M f p := by
  cases ax with
  | taut b s taut => exact (pattern_truth p b s).2 (taut _)
  | l1 v a b => exact normal_sound v.d p a b
  | l2 a =>
    exact (holds_imp _ _ _).2 (fun h => (holds_boxD _ _ _).2 (fun q pq =>
      (holds_boxD _ _ _).2 (fun r qr => (holds_boxD _ _ _).1 h _ (later_trans pq qr))))
  | l3 v a =>
    apply (holds_imp _ _ _).2; intro yes
    exact (holds_boxD _ _ _).2 (fun q pq => (v.flip.d.holds_modal _ _).2 ⟨p,flip_reach v pq,yes⟩)
  | l4 v a b => exact linear_sound v a b p
  | bk a b => exact normal_sound .c p a b
  | bt a => exact (holds_imp _ _ _).2 (fun h => (holds_boxD _ _ _).1 h p rfl)
  | be a => exact (holds_imp _ _ _).2 (fun h => (holds_boxD _ _ _).2 (fun q pq => (dia_settled pq _).1 h))
  | hn a =>
    apply (holds_imp _ _ _).2; rintro ⟨r,rp,ar⟩
    apply (holds_boxD _ _ _).2; intro q pq
    have before : M.tree.lt r.x q.x := (show p.x=q.x from pq) ▸ rp.2
    let s : Occ M := ⟨r.x,q.h,q.allowed,ancestor_mem q.h before q.through⟩
    exact ⟨s,⟨rfl,before⟩,r,rfl,ar⟩
  | mb => exact (holds_imp _ _ _).2 (fun endp => (holds_boxD _ _ _).2 (fun q pq => terminal_uniform p q pq endp))
  | anf n =>
    apply (holds_imp _ _ _).2; intro now
    exact (holds_boxD _ _ _).2 (fun q pq => (Iff.of_eq (congrArg (M.val n) pq)).1 now)

/-- Read the fresh marker at this single physical moment regardless of
which actual history passes through it. -/
def mark (M : Model.{u}) (n : Nat) (x : M.tree.Moment) : Model.{u} :=
  { M with val := fun a y => if a=n then y=x else M.val a y }

def copy {n : Nat} {x : M.tree.Moment} (p : Occ M) : Occ (mark M n x) := ⟨p.x,p.h,p.allowed,p.through⟩
def uncopy {n : Nat} {x : M.tree.Moment} (p : Occ (mark M n x)) : Occ M := ⟨p.x,p.h,p.allowed,p.through⟩

theorem mark_fresh (n : Nat) (x : M.tree.Moment) (a : Form) (fresh : ¬mentions n a) (p : Occ M) :
    Holds (mark M n x) a (copy p) ↔ Holds M a p := by
  induction a generalizing p with
  | atom k => simp [Holds,mark,copy,show k≠n from fresh]
  | bot => exact Iff.rfl
  | neg a ih => exact not_congr (ih fresh p)
  | conj a b ih ik => exact and_congr (ih (fun v=>fresh (.inl v)) p) (ik (fun v=>fresh (.inr v)) p)
  | future a ih =>
    constructor
    · rintro ⟨v,pv,yes⟩; exact ⟨uncopy v,pv,(ih fresh (uncopy v)).1 yes⟩
    · rintro ⟨v,pv,yes⟩; exact ⟨copy v,pv,(ih fresh v).2 yes⟩
  | past a ih =>
    constructor
    · rintro ⟨v,vp,yes⟩; exact ⟨uncopy v,vp,(ih fresh (uncopy v)).1 yes⟩
    · rintro ⟨v,vp,yes⟩; exact ⟨copy v,vp,(ih fresh v).2 yes⟩
  | dia a ih =>
    constructor
    · rintro ⟨v,pv,yes⟩; exact ⟨uncopy v,pv,(ih fresh (uncopy v)).1 yes⟩
    · rintro ⟨v,pv,yes⟩; exact ⟨copy v,pv,(ih fresh v).2 yes⟩

theorem original_full_sound {a : Form} (h : R a) : FullValid.{u} a := by
  induction h with
  | basic ax => exact fun M _ p => base_valid ax p
  | lc _ c => exact finite_LC_full_sound c
  | mp _ _ h k => exact fun M full p => (holds_imp _ _ _).1 (k _ full p) (h _ full p)
  | gen d _ ih => exact fun M full p => (holds_boxD _ _ _).2 (fun q _ => ih M full q)
  | irr n fresh prev ih =>
    intro M full p
    have good := ih (mark M n p.x) (show (mark M n p.x).Full from full) (copy p)
    apply (mark_fresh n p.x _ fresh p).1
    apply (holds_imp _ _ _).1 good
    constructor
    · simp [Holds,mark,copy]
    · apply (holds_boxD _ _ _).2
      intro r rp
      intro hit
      have eq : r.x=p.x := by simpa [Holds,mark] using hit
      have lt : M.tree.lt r.x p.x := rp.2
      exact M.tree.irrefl p.x ((Iff.of_eq (congrArg (fun y=>M.tree.lt y p.x) eq)).1 lt)

theorem full_iff_from_bundled (bc : BundledCompleteness.{u}) (a : Form) :
    R a ↔ FullValid.{u} a := ⟨original_full_sound,full_complete_from_bundled bc a⟩

end Ockhamist.Reynolds

