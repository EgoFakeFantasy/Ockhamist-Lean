import Ockhamist.NativeLC

namespace Ockhamist.Native
open Foundation FO
universe u

theorem base_in_R {a} (p : B a) : R a := by
  induction p with
  | basic h => exact .basic h
  | lc bad _ => cases bad
  | mp _ _ ia ib => exact .mp ia ib
  | gen d _ ih => exact .gen d ih
  | irr n fresh _ ih => exact .irr n fresh ih

theorem andIntro {L a b} (h : Derives L a) (k : Derives L b) : Derives L (a.and b) := by
  let σ : Nat→Fm := fun j=>if j=0 then a else b
  have val : ∀v,Reynolds.andIntroPattern.eval v := by
    intro v; change ¬(v 0 ∧ ¬(¬(v 1 ∧ ¬(v 0 ∧ v 1))))
    rintro ⟨a,h⟩; exact h (fun x=>x.2 ⟨a,x.1⟩)
  exact .mp k (.mp h (.basic (.taut Reynolds.andIntroPattern σ val)))

theorem all_intro {L} (xs : List Fm) (h : ∀a,a∈xs → Derives L a) : Derives L (Fm.allOf xs) := by
  induction xs with
  | nil => exact .basic (.taut (.neg .bot) (fun _=>Fm.bot) (fun _ f=>f))
  | cons a xs ih => exact andIntro (h _ (by simp)) (ih (fun q hx=>h _ (by simp [hx])))

theorem glob_intro {L a} (p : Derives L a) : Derives L a.glob := by
  have c : Derives L (Fm.box .c a) := .gen .c p
  have cf := andIntro c (.gen .f c)
  have o := Derives.gen .c cf
  exact andIntro o (.gen .p o)

theorem discharge {L a c} (hc : Derives L c) (p : Derives L (.neg ((.neg a : Fm).and c))) :
    Derives L a := by
  let σ : Nat→Fm := fun j=>if j=0 then a else c
  have val : ∀v,Reynolds.dischargePattern.eval v := by
    intro v; change ¬(v 1 ∧ ¬(¬(¬(¬v 0 ∧ v 1) ∧ ¬v 0)))
    exact fun ⟨vc,no⟩ => no (fun ⟨f,na⟩ => f ⟨na,vc⟩)
  exact .mp p (.mp hc (.basic (.taut Reynolds.dischargePattern σ val)))

theorem finite_global (bc : BundledComplete.{u}) {a} (no : ¬R a) (xs : List Fm) (laws : ∀f,f∈xs → R f) :
    ∃(M : Model.{u}) (p : Occ M),¬ Sat a p ∧ ∀f,f∈xs → ∀q : Occ M, Sat f q := by
  let c := Fm.allOf (xs.map Fm.glob)
  have proof : R c := all_intro _ (by rintro f hf; obtain ⟨g,mem,rfl⟩ := List.mem_map.mp hf; exact glob_intro (laws g mem))
  obtain ⟨M,p,bad,all⟩ := bc ((.neg a : Fm).and c) (fun h => no (discharge proof (base_in_R h)))
  exact ⟨M,p,bad,fun f mem => (sat_glob f p).1 ((sat_all _ p).1 all _ (List.mem_map_of_mem mem))⟩

theorem sequence (bc : BundledComplete.{u}) {a} (no : ¬R a) :
    ∃ M : Nat→Model.{u},∃p : ∀n,Occ (M n), (∀n,¬Sat a (p n)) ∧
      ∀f,R f → ∃k, ∀n,k≤n → ∀q : Occ (M n), Sat f q := by
  classical
  let tests (n : Nat) := ((List.range (n+1)).map Fm.nameAt).filter (fun f=>decide (R f))
  let app (n : Nat) := finite_global bc no (tests n) (fun f h => of_decide_eq_true (List.mem_filter.mp h).2)
  let M n := (app n).choose
  let p n := (app n).choose_spec.choose
  refine ⟨M,p,fun n=>(app n).choose_spec.choose_spec.1,?_⟩
  intro f rf; obtain ⟨k,rfl⟩ := Fm.nameAt_onto f
  exact ⟨k,fun n le=>(app n).choose_spec.choose_spec.2 _ (List.mem_filter.mpr
    ⟨List.mem_map_of_mem (List.mem_range.mpr (by omega)),decide_eq_true rf⟩)⟩

/-- Generic FO ultraproduct assembly on *native* theorem translations.
It uses no assumption about provability in the auxiliary diamond-AST
presentation. -/
theorem source (bc : BundledComplete.{u}) {a : Fm} (no : ¬R a) :
    ∃ (M : Model.{u}) (d : Occ M), DomainSaturated M ∧ ¬Sat a d ∧ ∀ f,R f → ∀p : Occ M,Sat f p := by
  obtain ⟨M,z,nz,ev⟩ := sequence bc no
  let A (n : Nat) := reify (M n)
  have re (n) : (A n).model=M n := reify_model _
  have pair (n) : ∃p : Occ (A n).model,¬Sat a p := by rw [re n]; exact ⟨z n,nz n⟩
  let p (n : Nat) := (pair n).choose
  let rep (n : Nat) := (A n).onto_occ (p n)
  let t (n : Nat) := (p n).x
  let b (n : Nat) := (rep n).choose
  let hit (n : Nat) := (rep n).choose_spec.choose
  let U := freeUltra
  let Q := ultraPresentation U A t b
  let x : Q.tree.Moment := pack U t
  let h : Q.H := pack U b
  have inc : Q.incidence x h := (binary_pack_iff (U:=U) (fun n=>(A n).incidence) t b).2 (U.up U.top (fun n _=>hit n))
  refine ⟨Q.model,Q.occ x h inc,domain_saturated_of_FO (ultra_twoSortSat U A t b),?_,?_⟩
  · let ψ := translate (m:=1) (h:=1) (Form.neg a.tr) 0 0
    have each (n) : Realize (A n) ψ (one (t n)) (one (b n)) :=
      (translate_spec _ (.neg a.tr) 0 0 _ _ (hit n)).2
        ((Iff.of_eq (congrArg (fun q=>¬Sat a q) (rep n).choose_spec.choose_spec)).2 (pair n).choose_spec)
    exact (translate_spec Q (.neg a.tr) 0 0 (one x) (one h) inc).1
      ((presentation_los U A t b ψ (one t) (one b)).2 (U.up U.top (fun n _=>each n)))
  · intro f rf; obtain ⟨k,hk⟩ := ev f rf
    apply (global_uniform Q f.tr).1
    apply transfer_uniform U (fun n=>underlying (A n)) t b _
    apply U.up (U.tail k)
    intro n kn; apply (global_uniform (A n) f.tr).2
    rw [re n]; exact hk n kn

/-- Printed-calculus completeness: B and R use only original universal
operators in their inductive syntax, including IRR's literal freshness
test and unrestricted (not necessarily distinct) finite LC parameters. -/
theorem complete_of_bundled (bc : BundledComplete.{u}) (a : Fm) : FullValid.{u} a.tr → R a := by
  classical
  intro valid; apply Classical.byContradiction; intro no
  obtain ⟨M,d,sat,neg,all⟩ := source bc no
  have lc (p : Occ M) (c : Cycle) : Holds M c.schema p :=
    (quoted_cycle c p).1 (all (NativeCycle.quote c).schema (.lc rfl _) p)
  obtain ⟨p,_,yes⟩ := Construction.old_faithful sat lc d d
  exact neg ((yes a.tr).1 (valid _ (Construction.really_full sat lc d) p))

end Ockhamist.Native

