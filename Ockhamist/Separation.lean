import Ockhamist.FiniteLC

/-! GS284.4–7: a saturated source's original formulas are separated by
Boolean/future formulas over the opaque, settled possibility tests ◇α.
These are not new atoms and no substitution principle is assumed. -/
namespace Ockhamist
inductive Frag where
  | base : Form → Frag
  | bot
  | neg : Frag → Frag
  | and : Frag → Frag → Frag
  | fut : Frag → Frag

def Frag.tr : Frag → Form
  | .base a => .dia a
  | .bot => .bot
  | .neg a => .neg a.tr
  | .and a b => .conj a.tr b.tr
  | .fut a => .future a.tr

def Frag.bigAnd : List Frag → Frag
  | [] => .neg .bot
  | a :: xs => .and a (bigAnd xs)

theorem Frag.bigAnd_spec {M : Model} (p : Occ M) (L : List Frag) :
    Holds M (Frag.bigAnd L).tr p ↔ ∀ a ∈ L, Holds M a.tr p := by
  induction L with
  | nil => simp [Frag.bigAnd,Frag.tr,Holds]
  | cons a L ih => simp [Frag.bigAnd,Frag.tr,Holds,ih]

def Agrees {M : Model} (p q : Occ M) := ∀ f : Frag, Holds M f.tr p ↔ Holds M f.tr q

theorem Agrees.symm {M : Model} {p q : Occ M} (a : Agrees p q) : Agrees q p :=
  fun f => (a f).symm

theorem Agrees.of_type {M : Model} {p q : Occ M} (a : SameType p q) : Agrees p q :=
  fun f => a f.tr

theorem frag_C_match {M : Model} (s : DomainSaturated M) {p q t : Occ M}
    (ag : Agrees p q) (pt : p.sameMoment t) :
    ∃ r : Occ M, q.sameMoment r ∧ SameType t r := by
  obtain ⟨r,qr,rt⟩ := (exact_image s .c q (theory t)).1
    (fun a ta => (ag (.base a)).1 ⟨t,pt,ta⟩)
  exact ⟨r,qr,fun a => ((theory_eq_iff r t).1 rt a).symm⟩

theorem frag_F_match {M : Model} (s : DomainSaturated M) {p q r : Occ M}
    (ag : Agrees p q) (pr : p.later r) :
    ∃ t : Occ M, q.later t ∧ Agrees r t := by
  classical
  let Γ (a : Form) := ∃ f : Frag, a = f.tr ∧ Holds M f.tr r
  let key (a : Form) : Frag := if h : Γ a then h.choose else .bot
  have spec {a} (ha : Γ a) : a = (key a).tr ∧ Holds M (key a).tr r := by
    simpa [key,ha] using ha.choose_spec
  obtain ⟨t,qt,full⟩ := s .f q Γ (by
    intro L incl
    let gs := L.map key
    have good : Holds M (Frag.bigAnd gs).tr r := (Frag.bigAnd_spec r gs).2 (fun f hf => by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
      exact (spec (incl a ha)).2)
    obtain ⟨t,qt,tt⟩ := (ag (.fut (Frag.bigAnd gs))).1 ⟨r,pr,good⟩
    exact ⟨t,qt,fun a ha => (spec (incl a ha)).1 ▸ (Frag.bigAnd_spec t gs).1 tt (key a) (List.mem_map_of_mem ha)⟩)
  have pos (f : Frag) (h : Holds M f.tr r) := full f.tr ⟨f,rfl,h⟩
  exact ⟨t,qt, fun f => ⟨pos f,fun h => Classical.byContradiction (fun no => pos (.neg f) no h)⟩⟩

def MomentLE {T : Tree} (x y : T.Moment) := x = y ∨ T.lt x y

private theorem switch_at_future {M : Model} {p q y z : Occ M} (a : Form)
    (px : p.sameMoment q) (yz : y.sameMoment z)
    (hy : y.h = p.h) (hz : z.h = q.h) (yp : MomentLE (T:=M.tree) y.x p.x)
    (atCurrent : Holds M (.future a) p → Holds M (.future a) q)
    (prior : ∀ {r t : Occ M}, r.sameMoment t → r.h = p.h → t.h = q.h →
      MomentLE (T:=M.tree) r.x p.x → Holds M a r → Holds M a t) :
    Holds M (.future a) y → Holds M (.future a) z := by
  rintro ⟨r,yr,ar⟩
  have hrp : r.h = p.h := yr.1.symm.trans hy
  have prx : p.h.val r.x := hrp ▸ r.through
  have lift (le : MomentLE (T:=M.tree) r.x p.x) : Holds M (.future a) z := by
    have mem : q.h.val r.x := le.elim
      (fun e => (e.trans px).symm ▸ q.through)
      (fun h => ancestor_mem q.h (px ▸ h) q.through)
    let t : Occ M := ⟨r.x,q.h,q.allowed,mem⟩
    exact ⟨t,⟨hz,yz ▸ yr.2⟩,prior (r:=r) (t:=t) rfl hrp rfl le ar⟩
  rcases p.h.property.1 prx p.through with e | rp | pr
  · exact lift (Or.inl e)
  · exact lift (Or.inr rp)
  · obtain ⟨t,qt,ta⟩ := atCurrent ⟨r,⟨hrp.symm,pr⟩,ar⟩
    have zt : M.tree.lt z.x t.x := by
      rcases yp with e | lt
      · exact (yz.symm.trans (e.trans px)) ▸ qt.2
      · exact M.tree.trans ((yz ▸ px ▸ lt) : M.tree.lt z.x q.x) qt.2
    exact ⟨t,⟨hz.trans qt.1,zt⟩,ta⟩

theorem frag_common_past {M : Model} {p q y z : Occ M} (px : p.sameMoment q)
    (hy : y.h = p.h) (hz : z.h = q.h) (yz : y.sameMoment z)
    (yp : MomentLE (T:=M.tree) y.x p.x) (ag : Agrees p q) : Agrees y z := by
  intro f
  induction f generalizing p q y z with
  | base a => exact dia_settled yz _
  | bot => exact Iff.rfl
  | neg a ih => exact not_congr (ih px hy hz yz yp ag)
  | and a b ia ib => exact and_congr (ia px hy hz yz yp ag) (ib px hy hz yz yp ag)
  | fut a ih =>
    have zy : MomentLE (T:=M.tree) z.x q.x := yz ▸ px ▸ yp
    exact ⟨switch_at_future a.tr px yz hy hz yp (ag (.fut a)).1
      (fun e v w l => (ih px v w e l ag).1),
      switch_at_future a.tr px.symm yz.symm hz hy zy (ag (.fut a)).2
        (fun e v w l => (ih px.symm v w e l ag.symm).1)⟩

theorem frag_P_match {M : Model} (s : DomainSaturated M) {p q r : Occ M}
    (ag : Agrees p q) (rp : r.later p) :
    ∃ t : Occ M, t.later q ∧ Agrees r t := by
  obtain ⟨k,pk,kq⟩ := frag_C_match s ag.symm (p:=q) (q:=p) (t:=q) rfl
  have hqk : Agrees p k := fun f => (ag f).trans (kq f.tr)
  have mem : k.h.val r.x := ancestor_mem k.h (pk ▸ rp.2) k.through
  let v : Occ M := ⟨r.x,k.h,k.allowed,mem⟩
  have rv : Agrees r v := frag_common_past pk rp.1 rfl rfl (Or.inr rp.2) hqk
  have vk : v.later k := ⟨rfl,pk ▸ rp.2⟩
  obtain ⟨t,tq,tv⟩ := (exact_image s .p q (theory v)).1
    (fun a va => (kq (.past a)).2 ⟨v,vk,va⟩)
  exact ⟨t,tq,fun f => (rv f).trans (((theory_eq_iff t v).1 tv f.tr).symm)⟩

theorem frag_separates {M : Model} (s : DomainSaturated M) {p q : Occ M}
    (ag : Agrees p q) : SameType p q := by
  intro φ
  induction φ generalizing p q with
  | atom a =>
    have atomC (r : Occ M) : Holds M (.dia (.atom a)) r ↔ Holds M (.atom a) r :=
      ⟨fun ⟨k,rk,h⟩ => (show M.val a r.x from rk.symm ▸ (show M.val a k.x from h)),fun h => ⟨r,rfl,h⟩⟩
    exact (atomC p).symm.trans ((ag (.base (.atom a))).trans (atomC q))
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih ag)
  | conj _ _ ia ib => exact and_congr (ia ag) (ib ag)
  | dia a _ => exact ag (.base a)
  | future a ih =>
    constructor
    · rintro ⟨r,pr,ar⟩
      obtain ⟨t,qt,rt⟩ := frag_F_match s ag pr
      exact ⟨t,qt,(ih rt).1 ar⟩
    · rintro ⟨r,qr,ar⟩
      obtain ⟨t,pt,rt⟩ := frag_F_match s ag.symm qr
      exact ⟨t,pt,(ih rt).1 ar⟩
  | past a ih =>
    constructor
    · rintro ⟨r,rp,ar⟩
      obtain ⟨t,tq,rt⟩ := frag_P_match s ag rp
      exact ⟨t,tq,(ih rt).1 ar⟩
    · rintro ⟨r,rq,ar⟩
      obtain ⟨t,tp,rt⟩ := frag_P_match s ag.symm rq
      exact ⟨t,tp,(ih rt).1 ar⟩


/-- GS284.7. No symmetry/transitivity of the abstract relation is needed if
the two back-and-forth clauses are supplied at every related pair. -/
theorem future_colour_separation {M : Model} (s : DomainSaturated M)
    (R : Occ M → Occ M → Prop)
    (col : ∀ p q, R p q → ∀ a, Holds M (.dia a) p ↔ Holds M (.dia a) q)
    (toQ : ∀ p q, R p q → ∀ t, p.later t → ∃ v, q.later v ∧ R t v)
    (toP : ∀ p q, R p q → ∀ v, q.later v → ∃ t, p.later t ∧ R t v)
    (p q : Occ M) (pq : R p q) : SameType p q := by
  apply frag_separates s
  intro f; induction f generalizing p q with
  | base a => exact col p q pq a
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih _ _ pq)
  | and _ _ ia ib => exact and_congr (ia _ _ pq) (ib _ _ pq)
  | fut a ih =>
    constructor
    · rintro ⟨t,pt,ta⟩
      obtain ⟨v,qv,tv⟩ := toQ p q pq t pt
      exact ⟨v,qv,(ih _ _ tv).1 ta⟩
    · rintro ⟨v,qv,va⟩
      obtain ⟨t,pt,tv⟩ := toP p q pq v qv
      exact ⟨t,pt,(ih _ _ tv).2 va⟩

end Ockhamist

