import Ockhamist.Omitted

namespace Ockhamist.Temporal
open Canonical
universe u
variable {M : Model.{u}}

/-- The F/P version of the compact finite test. -/
theorem region_type {T : Region M} (s : T.Saturated) (p q : Occ M) :
    (∀ a, Holds M a q → Holds M (T.test a) p) ↔ ∃ r, T.rel p r ∧ SameType r q := by
  constructor
  · intro tests
    obtain ⟨r,pr,agree⟩ := s p (fun f => Holds M f q) (by
      intro L yes
      obtain ⟨r,pr,all⟩ := (T.spec p _).1 (tests (Form.allOf L) ((holds_allOf L q).2 yes))
      exact ⟨r,pr,(holds_allOf L _).1 all⟩)
    exact ⟨r,pr,fun a => (theory_ext_of_imp q r agree a).symm⟩
  · rintro ⟨r,pr,eq⟩ a aq; exact (T.spec p a).2 ⟨r,pr,(eq a).2 aq⟩

inductive Way where | future | past

def Way.d : Way → Domain | .future => .f | .past => .p
def Way.le (w : Way) (x y : Occ M) := x = y ∨ w.d.reach x y

theorem Way.refl (w : Way) (x : Occ M) : w.le x x := Or.inl rfl

theorem Way.trans (w : Way) {x y z : Occ M} (xy : w.le x y) (yz : w.le y z) : w.le x z := by
  rcases xy with rfl|xy; exact yz
  rcases yz with rfl|yz; exact .inr xy
  cases w with
  | future => exact .inr (later_trans xy yz)
  | past => exact .inr (later_trans yz xy)

theorem Way.total (w : Way) {x y : Occ M} (h : x.h=y.h) : w.le x y ∨ w.le y x := by
  rcases x.h.property.1 x.through (h ▸ y.through) with xy|lt|gt
  · exact .inl (.inl (eq_of_occ xy h))
  · cases w with
    | future => exact .inl (.inr ⟨h,lt⟩)
    | past => exact .inr (.inr ⟨h,lt⟩)
  · cases w with
    | future => exact .inr (.inr ⟨h.symm,gt⟩)
    | past => exact .inl (.inr ⟨h.symm,gt⟩)

def temp (w : Way) (p q : Occ M) := TypeRel w.d (theory p) (theory q)
def weak (w : Way) (p q : Occ M) := SameType p q ∨ temp w p q

theorem weak_tests (w : Way) (sat : DomainSaturated M) (p q : Occ M) :
    weak w p q ↔ ∀ a, Holds M a q → Holds M ((w.d.region M).refl.test a) p := by
  rw [region_type (Region.refl_sat (w.d.sat_region sat))]
  constructor
  · rintro (same|edge)
    · exact ⟨p,Or.inl rfl,same⟩
    · obtain ⟨r,pr,eq⟩ := (exact_image sat w.d p (theory q)).1 edge
      exact ⟨r,Or.inr pr,(theory_eq_iff r q).1 eq⟩
  · rintro ⟨r,(rfl|pr),same⟩
    · exact .inl same
    · exact .inr ((exact_image sat w.d p _).2 ⟨r,pr,(theory_eq_iff r q).2 same⟩)

def Slice (p : Occ M) := {r : Occ M // r.h=p.h ∧ node r.x=node p.x}
def localEvent (w : Way) (p : Occ M) (f : Form) := ∃ i : Slice p,
  ∀ j : Slice p, w.le j.val i.val → Holds M f j.val

theorem finite_events (w : Way) (p : Occ M) (L : List Form) (ev : ∀ f ∈ L, localEvent w p f) :
    ∃ i : Slice p, ∀j : Slice p, w.le j.val i.val → ∀ f ∈ L, Holds M f j.val := by
  induction L with
  | nil => exact ⟨⟨p,rfl,rfl⟩,by simp⟩
  | cons f fs ih =>
    obtain ⟨i,fi⟩ := ev f (by simp)
    obtain ⟨j,fj⟩ := ih (fun f hf => ev f (List.mem_cons_of_mem _ hf))
    have merge (k : Slice p) (ki : w.le k.val i.val) (kj : w.le k.val j.val) :
        ∀r : Slice p, w.le r.val k.val → ∀g ∈ f::fs, Holds M g r.val := by
      intro r rk g hg; rcases List.mem_cons.mp hg with rfl | hg
      · exact fi _ (w.trans rk ki)
      · exact fj _ (w.trans rk kj) _ hg
    rcases w.total (i.property.1.trans j.property.1.symm) with ij|ji
    · exact ⟨i,merge i (w.refl _) ij⟩
    · exact ⟨j,merge j ji (w.refl _)⟩

/-- GS284.11: in a nonempty condensation slice of an actual designated
history, there is an original realized least/last temporal SCC. The result
does not claim there is a least/last actual moment. -/
theorem endpoint (w : Way) (sat : DomainSaturated M) (p : Occ M) :
    ∃ u : Slice p, ∀ q : Occ M, idx q=idx p → node q.x=node p.x → weak w u.val q := by
  have total : (temporalRegion M).Saturated :=
    Region.refl_sat (Region.join_sat (Domain.f.sat_region sat) (Domain.p.sat_region sat))
  obtain ⟨t,pt,all⟩ := total p (localEvent w p) (by
    intro L incl; obtain ⟨i,hi⟩ := finite_events w p L incl
    exact ⟨i.val,(temporalRegion_eq _ _).2 i.property.1.symm,hi i (w.refl _)⟩)
  have tnode : node t.x = node p.x := (node_theory sat _ _).2 (fun a na =>
    all a ⟨⟨p,rfl,rfl⟩,fun j _ => (node_theory sat _ _).1 j.property.2 a na⟩)
  refine ⟨⟨t,((temporalRegion_eq _ _).1 pt).symm,tnode⟩,fun q qi qn => (weak_tests w sat t q).2 ?_⟩
  intro a aq
  obtain ⟨r,pr,rq⟩ := idx_image sat qi (show q.h=q.h from rfl)
  have rn : node r.x=node p.x := (node_colour sat (type_colour rq)).trans qn
  refine all _ ⟨⟨r,pr.symm,rn⟩,fun j before => ((w.d.region M).refl.spec j.val a).2 ?_⟩
  exact ⟨r,before,(rq a).2 aq⟩

end Ockhamist.Temporal

