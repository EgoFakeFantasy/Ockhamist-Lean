import Ockhamist.NativeSound

namespace Ockhamist.Native
open Reynolds
universe u

/-- Boolean valuation treating every box expression as an independent
proposition. This is a syntactic TAUT test, not the model semantics. -/
def boolRead (v : Fm → Prop) : Fm → Prop
  | .atom n => v (.atom n)
  | .box d a => v (.box d a)
  | .neg a => ¬boolRead v a
  | .and a b => boolRead v a ∧ boolRead v b

noncomputable def idNum (a : Fm) : Nat := (Fm.nameAt_onto a).choose
theorem idNum_spec (a : Fm) : Fm.nameAt (idNum a)=a := (Fm.nameAt_onto a).choose_spec

noncomputable def skeleton : Fm → Pattern
  | .atom n => .var (idNum (.atom n))
  | .box d a => .var (idNum (.box d a))
  | .neg a => .neg (skeleton a)
  | .and a b => .and (skeleton a) (skeleton b)

theorem restore_skeleton (a : Fm) : nativePattern (skeleton a) Fm.nameAt=a := by
  induction a with
  | atom _ | box _ _ _ => exact idNum_spec _
  | neg _ ih => exact congrArg Fm.neg ih
  | and _ _ ih ik => simp only [skeleton,nativePattern,ih,ik]

theorem skeleton_eval (a : Fm) (v : Nat→Prop) :
    (skeleton a).eval v ↔ boolRead (fun q=>v (idNum q)) a := by
  induction a with
  | atom _ | box _ _ _ => exact Iff.rfl
  | neg _ ih => exact not_congr ih
  | and _ _ ih ik => exact and_congr ih ik

theorem byBool {L : Bool} (a : Fm) (proof : ∀v,boolRead v a) : Derives L a :=
  restore_skeleton a ▸ Derives.basic (.taut (skeleton a) Fm.nameAt (fun v=>(skeleton_eval a v).2 (proof _)))

@[simp] theorem read_imp (v) (a b : Fm) : boolRead v (a.imp b) ↔ (boolRead v a → boolRead v b) :=
  ⟨fun h ha=>Classical.byContradiction (fun hb=>h ⟨ha,hb⟩),fun h ⟨ha,hb⟩=>hb (h ha)⟩

@[simp] theorem read_disj (v) (a b : Fm) : boolRead v (a.disj b) ↔ boolRead v a ∨ boolRead v b :=
  ⟨fun h=>Classical.byContradiction (fun none=>h ⟨fun a=>none (.inl a),fun b=>none (.inr b)⟩),
   fun yes h=>yes.elim h.1 h.2⟩

@[simp] theorem read_neg (v) (a : Fm) : boolRead v a.neg ↔ ¬boolRead v a := Iff.rfl
@[simp] theorem read_and (v) (a b : Fm) : boolRead v (a.and b) ↔ boolRead v a ∧ boolRead v b := Iff.rfl
@[simp] theorem read_false (v) : ¬boolRead v Fm.bot := fun h=>h.2 h.1

theorem read_all (v) (xs : List Fm) : boolRead v (Fm.allOf xs) ↔ ∀a,a∈xs→boolRead v a := by
  induction xs with
  | nil => simp [Fm.allOf]
  | cons a xs ih => simpa only [Fm.allOf,read_and,List.forall_mem_cons,ih]

theorem lift1 {L a b} (h : Derives L a) (consequence : ∀v,boolRead v a → boolRead v b) : Derives L b :=
  .mp h (byBool _ (fun v=>(read_imp _ _ _).2 (consequence v)))
theorem lift2 {L a b c} (h : Derives L a) (k : Derives L b)
    (consequence : ∀v,boolRead v a → boolRead v b → boolRead v c) : Derives L c :=
  .mp k (lift1 h (fun v ha=>(read_imp _ _ _).2 (consequence v ha)))

abbrev Ent (a b : Fm) := B (a.imp b)
theorem ent_bool {a b} (c : ∀v,boolRead v a → boolRead v b) : Ent a b :=
  byBool _ (fun v=>(read_imp _ _ _).2 (c v))
theorem ent_refl (a) : Ent a a := ent_bool (fun _ ha=>ha)
theorem ent_trans {a b c} (ab : Ent a b) (bc : Ent b c) : Ent a c :=
  lift2 ab bc (fun v x y=>(read_imp _ _ _).2 (fun h=>(read_imp _ _ _).1 y ((read_imp _ _ _).1 x h)))
theorem ent_both {a b c} (ab : Ent a b) (ac : Ent a c) : Ent a (b.and c) :=
  lift2 ab ac (fun v x y=>(read_imp _ _ _).2 (fun h=>⟨(read_imp _ _ _).1 x h,(read_imp _ _ _).1 y h⟩))
theorem contra {a b} (ab : Ent a b) : Ent b.neg a.neg :=
  lift1 ab (fun v h=>(read_imp _ _ _).2 (fun nb ha=>nb ((read_imp _ _ _).1 h ha)))

theorem boxK (d : Domain) (a b : Fm) :
    B ((Fm.box d (a.imp b)).imp ((Fm.box d a).imp (Fm.box d b))) := by
  cases d with
  | f => exact .basic (.l1 .forward a b)
  | p => exact .basic (.l1 .back a b)
  | c => exact .basic (.bk a b)
theorem box_mono (d : Domain) {a b} (ab : Ent a b) : Ent (Fm.box d a) (Fm.box d b) :=
  .mp (.gen d ab) (boxK d a b)
theorem dia_mono (d : Domain) {a b} (ab : Ent a b) : Ent (Fm.poss d a) (Fm.poss d b) :=
  contra (box_mono d (contra ab))

theorem box_conj (d : Domain) (a b : Fm) : Ent ((Fm.box d a).and (Fm.box d b)) (Fm.box d (a.and b)) := by
  have pair : B (a.imp (b.imp (a.and b))) := byBool _ (by intro v; simp; grind)
  have out : B ((Fm.box d a).imp (Fm.box d (b.imp (a.and b)))) := .mp (.gen d pair) (boxK d _ _)
  exact lift2 out (boxK d b (a.and b)) (by intro v; simp; grind)

theorem box_all (d : Domain) (xs : List Fm) :
    Ent (Fm.allOf (xs.map (Fm.box d))) (Fm.box d (Fm.allOf xs)) := by
  induction xs with
  | nil =>
    have h : B (Fm.box d (Fm.allOf [])) := .gen d (byBool _ (by simp [Fm.allOf]))
    exact lift1 h (by intro v; simp; grind)
  | cons a xs ih =>
    have h : Ent ((Fm.box d a).and (Fm.allOf (xs.map (Fm.box d))))
        ((Fm.box d a).and (Fm.box d (Fm.allOf xs))) := lift1 ih (by intro v; simp; grind)
    exact ent_trans h (box_conj d a (Fm.allOf xs))

/-- Classical finite consistency of a single conjunction, actual B only. -/
def Cons (a : Fm) := ¬ B a.neg
theorem cons_of_ent {a b} (h : Cons a) (ab : Ent a b) : Cons b := fun bad =>
  h (.mp bad (contra ab))
theorem double_neg {a} : Ent a.neg.neg a := ent_bool (by simp)
theorem into_double {a} : Ent a a.neg.neg := ent_bool (by simp)
theorem consistent_name (a : Fm) (n : Nat) (fresh : ¬a.mentions n) (ok : Cons a) :
    Cons (a.and ((Fm.atom n).and (Fm.box .p (.neg (.atom n))))) := by
  intro bad
  apply ok
  apply Derives.irr n (a:=a.neg) fresh
  exact lift1 bad (by intro v; simp; grind)

end Ockhamist.Native

