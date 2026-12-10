import Ockhamist.Temporal

namespace Ockhamist.Temporal
open Canonical Construction
universe u
variable {M : Model.{u}}

abbrev Flow (p q : Occ M) := temp .future p q
def Core (u x : Occ M) := Flow u x ∧ Flow x u

theorem flow_trans {p q r : Occ M} (pq : Flow p q) (qr : Flow q r) : Flow p r := by
  intro f rf
  obtain ⟨v,pv,⟨w,vw,wf⟩⟩ := pq (.future f) (qr f rf)
  exact ⟨w,later_trans pv vw,wf⟩

theorem real_flow {p q : Occ M} (pq : p.later q) : Flow p q := fun a aq => ⟨q,pq,aq⟩

theorem flow_image (sat : DomainSaturated M) {p q : Occ M} (h : Flow p q) :
    ∃ r, p.later r ∧ SameType r q := by
  obtain ⟨r,pr,rq⟩ := (exact_image sat .f p _).1 h
  exact ⟨r,pr,(theory_eq_iff _ _).1 rq⟩

theorem flow_of_same {p q p' q' : Occ M} (ep : SameType p p') (eq : SameType q q')
    (h : Flow p q) : Flow p' q' := fun a aq => (ep (.future a)).1 (h a ((eq a).2 aq))

theorem type_refl (p : Occ M) : SameType p p := fun _ => Iff.rfl
theorem type_sym {p q : Occ M} (h : SameType p q) : SameType q p := fun a => (h a).symm

theorem weak_of_reverse {p q : Occ M} (h : weak .future p q) (r : Flow q p) : Flow p q :=
  h.elim (fun eq => flow_of_same (type_sym eq) eq r) id

/-- Each temporal strong class has at most one complete type of any fixed
moment colour. No extensional equality of time points is asserted. -/
theorem same_colour_same_core (sat : DomainSaturated M) {p q : Occ M} (col : ColourEq p.x q.x)
    (pq : Flow p q) (qp : Flow q p) : SameType p q := by
  apply frag_separates sat
  intro g; induction g with
  | base a => exact (dia_pos p a).trans ((col a).trans (dia_pos q a).symm)
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr ih
  | and _ _ ih jh => exact and_congr ih jh
  | fut g ih =>
    constructor
    · rintro ⟨t,pt,yes⟩; exact flow_trans qp (real_flow pt) g.tr yes
    · rintro ⟨t,qt,yes⟩; exact flow_trans pq (real_flow qt) g.tr yes

theorem type_idx {p q : Occ M} (e : SameType p q) : idx p = idx q :=
  Subtype.ext (funext (fun a => propext (e (.anyTime a))))

theorem flow_rank (sat : DomainSaturated M) {p q : Occ M} (pq : Flow p q) :
    idx p=idx q ∧ Sub (node p.x) (node q.x) := by
  obtain ⟨r,pr,rq⟩ := flow_image sat pq
  exact ⟨(idx_history pr.1).trans (type_idx rq),node_colour sat (type_colour rq) ▸ edge_sub sat pr⟩

theorem flow_strict (sat : DomainSaturated M) {p q : Occ M}
    (comp : idx p = idx q) (inc : Strict (node p.x) (node q.x)) : Flow p q := by
  obtain ⟨r,pr,rq⟩ := (spectrum sat).order_image p q ((comp_eq_idx p q).2 comp) inc
  exact flow_of_same (type_refl p) rq (real_flow pr)

theorem core_unique (sat : DomainSaturated M) {t p q : Occ M} (up : Core t p) (uq : Core t q)
    (colour : ColourEq p.x q.x) : SameType p q :=
  same_colour_same_core sat colour (flow_trans up.2 uq.1) (flow_trans uq.2 up.1)

structure Initial (t : Occ M) : Prop where
  loop : Flow t t
  all_future : ∀ q, Flow t q ↔ idx t=idx q ∧ Sub (node t.x) (node q.x)
  all_past : ∀ q, Flow q t ↔ idx q=idx t ∧ (Strict (node q.x) (node t.x) ∨ Core t q)
  /-- Every source colour in D occurs on the same actual history strictly
  before the chosen initial-type point, with a type in its initial SCC. -/
  all_colours : ∀ q : Occ M, node q.x=node t.x → ∃ r, r.later t ∧ ColourEq q.x r.x ∧ Core t r

/-- Genuine initial-kernel time type at ANY chosen incident component of a
cyclic node; no extra time-SCC or colour-uniqueness assumption is supplied. -/
theorem initial_kernel (sat : DomainSaturated M) (p : Occ M) (cy : Before p.x p.x) :
    ∃ t : Occ M, t.h = p.h ∧ node t.x = node p.x ∧ Initial t := by
  obtain ⟨v,min⟩ := endpoint .future sat p
  let t := v.val
  have tn : node t.x=node p.x := v.property.2
  have ti : idx t = idx p := idx_history v.property.1
  have colours (q : Occ M) (qn : node q.x=node t.x) : ∃ r, r.later t ∧ ColourEq q.x r.x ∧ Core t r := by
    have pqt := (node_iff sat).1 (qn.trans tn)
    have trp := (node_iff sat).1 tn
    have qt : Before q.x t.x := before_pre sat (pre_before sat pqt.1 cy) trp.2
    obtain ⟨r,rt,qr⟩ := before_ancestor sat t q.x qt
    have rf : Flow r t := real_flow rt
    have rn : node r.x = node p.x := (node_colour sat qr).symm.trans (qn.trans tn)
    have weak := min r ((idx_history rt.1).trans ti) rn
    exact ⟨r,rt,qr,weak_of_reverse weak rf,rf⟩
  obtain ⟨w,_,_,cw⟩ := colours t rfl
  have tt : Flow t t := flow_trans cw.1 cw.2
  have ahead (q : Occ M) (same : idx t=idx q) (le : Sub (node t.x) (node q.x)) : Flow t q := by
    classical
    by_cases back : Sub (node q.x) (node t.x)
    · have eq := (node_iff sat).2 ⟨(sub_iff sat).1 back,(sub_iff sat).1 le⟩
      rcases min q (same.symm.trans ti) (eq.trans tn) with st|f
      · exact flow_of_same (type_refl t) st tt
      · exact f
    · exact flow_strict sat same ⟨le,back⟩
  refine ⟨t,v.property.1,tn,tt,fun q => ⟨flow_rank sat,fun h => ahead q h.1 h.2⟩,?_,colours⟩
  intro q
  constructor
  · intro qt
    obtain ⟨same,le⟩ := flow_rank sat qt
    classical
    by_cases back : Sub (node t.x) (node q.x)
    · exact ⟨same,.inr ⟨ahead q same.symm back,qt⟩⟩
    · exact ⟨same,.inl ⟨le,back⟩⟩
  · rintro ⟨same,lt|k⟩
    · exact flow_strict sat same lt
    · exact k.2

end Ockhamist.Temporal

