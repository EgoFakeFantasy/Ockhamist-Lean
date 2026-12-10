import Ockhamist.Restart

namespace Ockhamist.Restart
universe u
variable {S : Spec.{u}}

theorem stay_here (b : S.T.Hist) (f) (x) : (stay b f).val (.here x) ↔ b.val x := Iff.rfl
theorem stay_next (b : S.T.Hist) (f) (k) (p) : ¬ (stay b f).val (.next k p) := id
theorem pass_here (k : S.K) (t : S.tree.Hist) (x) : (pass k t).val (.here x) ↔ (S.branch k).val x := Iff.rfl
theorem pass_next (k : S.K) (t : S.tree.Hist) (j p) :
    (pass k t).val (.next j p) ↔ j=k ∧ t.val p := by
  constructor
  · rintro ⟨x,hx,e⟩; cases e; exact ⟨rfl,hx⟩
  · rintro ⟨rfl,h⟩; exact ⟨p,h,rfl⟩

def word : List S.K → S.tree.Hist → S.tree.Hist
  | [],h => h
  | k::rest,h => pass k (word rest h)

def Stops (h : S.tree.Hist) := ∃ (xs : List S.K) (b : S.T.Hist) (free : ∀ k,S.branch k ≠ b),
  word xs (stay b free) = h

def Endless (h : S.tree.Hist) := ¬ Stops h
abbrev State (S : Spec) := {h : S.tree.Hist // Endless h}

theorem split_endless (a : State S) : ∃ k, ∃ t : State S, pass k t.val=a.val := by
  rcases decompose a.val with ⟨b,free,e⟩|⟨k,t,e⟩
  · exact (a.property ⟨[],b,free,e⟩).elim
  · refine ⟨k,⟨t,?_⟩,e⟩
    rintro ⟨xs,b,free,eq⟩; exact a.property ⟨k::xs,b,free,(congrArg (pass k) eq).trans e⟩

noncomputable def key (a : State S) := (split_endless a).choose
noncomputable def step (a : State S) := (split_endless a).choose_spec.choose

theorem step_eq (a : State S) : pass (key a) (step a).val = a.val := (split_endless a).choose_spec.choose_spec

noncomputable def run (a : State S) : Nat → State S := Nat.rec a (fun _ => step)
noncomputable def stream (a : State S) (n : Nat) := key (run a n)
theorem run_shift (a : State S) (n) : run (step a) n = run a (n+1) := by
  induction n with | zero => rfl | succ n ih => exact congrArg step ih

def Route (s : Nat → S.K) : Pt S → Prop
  | .here x => (S.branch (s 0)).val x
  | .next j p => j=s 0 ∧ Route (fun n => s (n+1)) p

theorem route_of_state (a : State S) (p : Pt S) : a.val.val p ↔ Route (stream a) p := by
  induction p generalizing a with
  | here x =>
    exact (Iff.of_eq (congrArg (fun h : S.tree.Hist => h.val (.here x)) (step_eq a))).symm.trans
      (pass_here _ _ x)
  | next j v ih =>
    have e : stream (step a) = fun n => stream a (n+1) :=
      funext (fun n => congrArg key (run_shift a n))
    exact (Iff.of_eq (congrArg (fun h : S.tree.Hist => h.val (.next j v)) (step_eq a))).symm.trans
      ((pass_next _ _ _ _).trans (and_congr Iff.rfl ((ih (step a)).trans (Iff.of_eq (congrArg (fun s => Route s v) e)))))

theorem comparable_deeper {k j : S.K} {x y : Pt S} (cmp : Cmp (.next k x) (.next j y)) : k=j ∧ Cmp x y := by
  rcases cmp with e|l|r
  · cases e; exact ⟨rfl,.inl rfl⟩
  · cases l with | deeper _ g => exact ⟨rfl,.inr (.inl g)⟩
  · cases r with | deeper _ g => exact ⟨rfl,.inr (.inr g)⟩

theorem route_chain (s : Nat → S.K) : S.tree.Chain (Route s) := by
  intro x; induction x generalizing s with
  | here a =>
    rintro y h g; cases y with
    | here b => exact base_cmp ((S.branch (s 0)).property.1 h g)
    | next j y => obtain ⟨rfl,_⟩ := g; exact Or.inr (Or.inl (.enter h))
  | next k x ih =>
    rintro y ⟨ek,hx⟩ hy; cases y with
    | here b => subst k; exact .inr (.inr (.enter hy))
    | next j y =>
      obtain ⟨ej,g⟩ := hy
      subst k; subst j; exact deep_cmp _ (ih _ hx g)

theorem route_max (s : Nat → S.K) : S.tree.MaxChain (Route s) := by
  apply Address.max_from_comp (route_chain s)
  intro x; induction x generalizing s with
  | here a =>
    intro cmp
    obtain ⟨z,hz⟩ := Attachment.hist_nonempty S.nonempty (S.branch (s 1))
    rcases cmp (.next (s 0) (.here z)) ⟨rfl,hz⟩ with eq|l|r
    · cases eq
    · cases l with | enter h => exact h
    · cases r
  | next k p ih =>
    intro cmp
    obtain ⟨z,hz⟩ := Attachment.hist_nonempty S.nonempty (S.branch (s 1))
    have keyEq := (comparable_deeper (cmp (.next (s 0) (.here z)) ⟨rfl,hz⟩)).1
    refine ⟨keyEq,ih _ (fun y hy => (comparable_deeper (cmp (.next (s 0) y) ⟨rfl,hy⟩)).2)⟩

def endlessHist (s : Nat → S.K) : S.tree.Hist := ⟨Route s,route_max s⟩

/-- Every maximal restart history EITHER makes finitely many pure exits and
then stays in a non-pure base history, OR is exactly an infinite stream of
entire pure histories. The converse includes every possible infinite stream. -/
theorem actual_restart (h : S.tree.Hist) : Stops h ∨ ∃ s : Nat → S.K, endlessHist s=h := by
  classical
  by_cases finite : Stops h
  · exact .inl finite
  · let t : State S := ⟨h,finite⟩
    exact .inr ⟨stream t,Subtype.ext (funext (fun p => propext (route_of_state t p).symm))⟩

end Ockhamist.Restart

