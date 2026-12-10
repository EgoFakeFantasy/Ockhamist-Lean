import Ockhamist.Concrete
import Ockhamist.Separation

namespace Ockhamist

def Region.join {M : Model} (A B : Region M) : Region M where
  rel p q := A.rel p q ∨ B.rel p q
  test a := (A.test a).disj (B.test a)
  spec p a := by
    rw [holds_disj,A.spec,B.spec]
    constructor
    · rintro (⟨q,h,g⟩|⟨q,h,g⟩)
      · exact ⟨q,Or.inl h,g⟩
      · exact ⟨q,Or.inr h,g⟩
    · rintro ⟨q,(h|h),g⟩
      · exact Or.inl ⟨q,h,g⟩
      · exact Or.inr ⟨q,h,g⟩

theorem Region.join_sat {M : Model} {A B : Region M}
    (sa : A.Saturated) (sb : B.Saturated) : (A.join B).Saturated := by
  classical
  intro p Γ fin
  let ok (L : List Form) := ∃ q, A.rel p q ∧ ∀ a ∈ L, Holds M a q
  by_cases h : ∀ L, (∀ a ∈ L, Γ a) → ok L
  · obtain ⟨q,pq,qa⟩ := sa p Γ h
    exact ⟨q,Or.inl pq,qa⟩
  · have obs : ∃ L, (∀ a ∈ L, Γ a) ∧ ¬ ok L := by
      apply Classical.byContradiction; intro none
      exact h (fun L inc => Classical.byContradiction (fun no => none ⟨L,inc,no⟩))
    obtain ⟨W,wi,wn⟩ := obs
    obtain ⟨q,pq,qa⟩ := sb p Γ (by
      intro L incl
      obtain ⟨q,hq,qa⟩ := fin (W++L) (fun a ha => (List.mem_append.mp ha).elim (wi a) (incl a))
      rcases hq with l | r
      · exact (wn ⟨q,l,fun a ha => qa a (List.mem_append_left _ ha)⟩).elim
      · exact ⟨q,r,fun a ha => qa a (List.mem_append_right _ ha)⟩)
    exact ⟨q,Or.inr pq,qa⟩

theorem eq_of_occ {M : Model} {p q : Occ M} (x : p.x = q.x) (h : p.h = q.h) : p = q := by
  cases p; cases q; cases x; cases h; rfl

def temporalRegion (M : Model) : Region M := ((Domain.f.region M).join (Domain.p.region M)).refl

theorem temporalRegion_eq {M : Model} (p q : Occ M) :
    (temporalRegion M).rel p q ↔ p.h = q.h := by
  constructor
  · rintro (rfl|f|b)
    · rfl
    · exact f.1
    · exact b.1.symm
  · intro eq
    rcases p.h.property.1 p.through (eq ▸ q.through) with e | f | b
    · exact Or.inl (eq_of_occ e eq)
    · exact Or.inr (Or.inl ⟨eq,f⟩)
    · exact Or.inr (Or.inr ⟨eq.symm,b⟩)

theorem idx_image {M : Model} (sat : DomainSaturated M) {p q t : Occ M}
    (e : idx p = idx q) (h : p.h = t.h) : ∃ r : Occ M, q.h = r.h ∧ SameType r t := by
  have ss : (temporalRegion M).Saturated :=
    Region.refl_sat (Region.join_sat (Domain.f.sat_region sat) (Domain.p.sat_region sat))
  obtain ⟨r,qr,rt⟩ := ss q (fun a => Holds M a t) (by
    intro L incl
    let a := Form.allOf L
    have ep : (idx p).val a := (anyTime_iff a).2 ⟨t,h,(holds_allOf L t).2 incl⟩
    obtain ⟨r,qr,ar⟩ := (anyTime_iff (p:=q) a).1 (show (idx q).val a from e ▸ ep)
    exact ⟨r,(temporalRegion_eq q r).2 qr,(holds_allOf _ _).1 ar⟩)
  exact ⟨r,(temporalRegion_eq _ _).1 qr,fun a => (theory_ext_of_imp t r rt a).symm⟩

def SameColour {M : Model} (p q : Occ M) :=
  ∀ a, Holds M (.dia a) p ↔ Holds M (.dia a) q

def AtNode {M : Model} (S : Spectrum M) (D : S.Node) (i : S.Component) (p : Occ M) :=
  S.node p.x = D ∧ S.component p.h = i

/-- Support absorption without a separate terminal SCC invocation: same-colour
slice types may be identified iff the identification matches all future types.
The strictly later-node case needs the source's order-image, not an arbitrary
choice of a representative. -/
theorem absorb_full_colours {M : Model} (sat : DomainSaturated M) (S : Spectrum M)
    (D : S.Node) (i : S.Component)
    (allcol : ∀ p q, AtNode S D i p → AtNode S D i q →
      ∃ r, p.later r ∧ AtNode S D i r ∧ SameColour r q) :
    ∀ p q, AtNode S D i p → AtNode S D i q → ∃ r, p.later r ∧ SameType r q := by
  let inside := AtNode S D i
  let R (p q : Occ M) := SameType p q ∨ (inside p ∧ inside q ∧ SameColour p q)
  have flip {p q : Occ M} : R p q → R q p := by
    rintro (eq|⟨a,b,c⟩)
    · exact Or.inl (fun f => (eq f).symm)
    · exact Or.inr ⟨b,a,fun f => (c f).symm⟩
  have forth (p q : Occ M) (rpq : R p q) (t : Occ M) (pt : p.later t) :
      ∃ v, q.later v ∧ R t v := by
    rcases rpq with eq | ⟨hp,hq,_⟩
    · obtain ⟨v,qv,et⟩ := (exact_image sat .f q (theory t)).1
        (fun a ta => (eq (.future a)).1 ⟨t,pt,ta⟩)
      exact ⟨v,qv,Or.inl ((theory_eq_iff t v).1 et.symm)⟩
    · have ct : S.component t.h = i := (congrArg S.component pt.1).symm.trans hp.2
      rcases S.time_mono pt with nt | nt
      · have ht : inside t := ⟨nt.symm.trans hp.1,ct⟩
        obtain ⟨v,qv,hv,cv⟩ := allcol q t hq ht
        exact ⟨v,qv,Or.inr ⟨ht,hv,fun a => (cv a).symm⟩⟩
      · have qt : S.lt (S.node q.x) (S.node t.x) := (hp.1.trans hq.1.symm) ▸ nt
        obtain ⟨v,qv,vt⟩ := S.order_image q t (hq.2.trans ct.symm) qt
        exact ⟨v,qv,Or.inl (fun a => (vt a).symm)⟩
  have full (p q : Occ M) (hpq : R p q) : SameType p q :=
    future_colour_separation sat R
      (fun _ _ h => h.elim (fun e a => e (.dia a)) (fun h => h.2.2)) forth
      (fun p q h v qv => by obtain ⟨t,pt,vt⟩ := forth q p (flip h) v qv; exact ⟨t,pt,flip vt⟩)
      p q hpq
  intro p q hp hq
  obtain ⟨r,pr,hr,cr⟩ := allcol p q hp hq
  exact ⟨r,pr,full r q (Or.inr ⟨hr,hq,cr⟩)⟩

end Ockhamist

