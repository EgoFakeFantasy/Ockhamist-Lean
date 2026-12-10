import Ockhamist.NativeSource

namespace Ockhamist.Native
universe u
variable {M : Model.{u}}

theorem triv_agrees (a : Fm) : Agrees (M:=M) a a.tr := fun _=>Iff.rfl
theorem and_same {a c : Fm} {b d : Form} (e : Agrees (M:=M) a b) (f : Agrees (M:=M) c d) :
    Agrees (M:=M) (a.and c) (b.conj d) := fun p=>and_congr (e p) (f p)
theorem disj_same {a c : Fm} {b d : Form} (e : Agrees (M:=M) a b) (f : Agrees (M:=M) c d) :
    Agrees (M:=M) (a.disj c) (b.disj d) :=
  fun p=>not_congr (and_congr (not_congr (e p)) (not_congr (f p)))

theorem base_valid {f : Fm} (b : Base f) (p : Occ M) : Sat f p := by
  cases b with
  | taut b σ yes => exact (pat_sat b σ p).2 (yes _)
  | l1 v a b => exact Reynolds.normal_sound v.d p a.tr b.tr
  | l2 a => exact Reynolds.base_valid (.l2 a.tr) p
  | l3 v a =>
    apply (imp_congr (triv_agrees a) (box_congr v.d (poss_congr v.flip.d (triv_agrees a))) p).2
    exact Reynolds.base_valid (.l3 v a.tr) p
  | l4 v a b =>
    let P := fun {x : Fm} {y : Form} (h : Agrees (M:=M) x y) => poss_congr v.d h
    let A := triv_agrees (M:=M) a; let B := triv_agrees (M:=M) b
    apply (imp_congr (and_same (P A) (P B)) (disj_same (P (and_same A B))
      (disj_same (P (and_same A (P B))) (P (and_same B (P A))))) p).2
    exact Reynolds.linear_sound v a.tr b.tr p
  | bk a b => exact Reynolds.normal_sound .c p a.tr b.tr
  | bt a => exact Reynolds.base_valid (.bt a.tr) p
  | be a =>
    apply (imp_congr (poss_congr .c (triv_agrees a)) (box_congr .c (poss_congr .c (triv_agrees a))) p).2
    exact Reynolds.base_valid (.be a.tr) p
  | hn a =>
    apply (imp_congr (poss_congr .p (triv_agrees a))
      (box_congr .c (poss_congr .p (poss_congr .c (triv_agrees a)))) p).2
    exact Reynolds.base_valid (.hn a.tr) p
  | mb =>
    have bot : Agrees (M:=M) Fm.bot Form.bot := fun _=>⟨fun h=>h.2 h.1,False.elim⟩
    exact (imp_congr (box_congr .f bot) (box_congr .c (box_congr .f bot)) p).2 (Reynolds.base_valid .mb p)
  | anf n => exact Reynolds.base_valid (.anf n) p

theorem native_mentions (n : Nat) (a : Fm) : Reynolds.mentions n a.tr ↔ a.mentions n := by
  induction a with
  | atom _ => exact Iff.rfl
  | neg _ ih => exact ih
  | and _ _ ih ik => exact or_congr ih ik
  | box d a ih => cases d <;> exact ih

theorem sound {a : Fm} (proof : R a) : FullValid.{u} a.tr := by
  induction proof with
  | basic b => exact fun _ _ p=>base_valid b p
  | lc _ c => exact cycle_sound c
  | mp _ _ h k => exact fun M full p=>(holds_imp _ _ _).1 (k _ full p) (h _ full p)
  | gen d _ ih => exact fun M full p=>(holds_boxD _ _ _).2 (fun q _=>ih M full q)
  | @irr n a fr _ ih =>
    intro M full p
    let Q := Reynolds.mark M n p.x
    let q : Occ Q := Reynolds.copy p
    have premise := ih Q (show Q.Full from full) q
    apply (Reynolds.mark_fresh n p.x a.tr (fun yes=>fr ((native_mentions n a).1 yes)) p).1
    apply (holds_imp _ _ _).1 premise
    constructor
    · simp [q,Q,Reynolds.copy,Reynolds.mark,Fm.tr,Holds]
    · apply (holds_boxD _ _ _).2
      intro r rp hit
      have eq : r.x=p.x := by simpa [Q,Reynolds.mark,Fm.tr,Holds] using hit
      have lt : M.tree.lt r.x p.x := rp.2
      exact M.tree.irrefl p.x ((Iff.of_eq (congrArg (fun y=>M.tree.lt y p.x) eq)).1 lt)

theorem full_iff_of_bundled (bc : BundledComplete.{u}) (a : Fm) : R a ↔ FullValid.{u} a.tr :=
  ⟨sound,complete_of_bundled bc a⟩

end Ockhamist.Native

