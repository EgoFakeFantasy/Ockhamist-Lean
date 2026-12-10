import Ockhamist.Hilbert

namespace Ockhamist.Native

def rev : Domain → Domain | .f=>.p | .p=>.f | .c=>.c
theorem rev_rev (d) : rev (rev d)=d := by cases d <;> rfl
def name (n : Nat) := (Fm.atom n).and (Fm.box .p (.neg (.atom n)))

theorem box_dia_mix (d : Domain) (a b : Fm) :
    Ent ((Fm.box d a).and (Fm.poss d b)) (Fm.poss d (a.and b)) := by
  let z := (a.and b).neg
  have step : Ent ((Fm.box d a).and (Fm.box d z)) (Fm.box d b.neg) :=
    ent_trans (box_conj d _ _) (box_mono d (ent_bool (by intro v; simp [z]; grind)))
  apply lift1 step
  intro v; simp [Fm.poss,z]; grind

theorem unit (d : Domain) (a : Fm) : Ent a (Fm.box d (Fm.poss (rev d) a)) := by
  cases d with
  | f => exact .basic (.l3 .forward _)
  | p => exact .basic (.l3 .back _)
  | c =>
    have start : Ent a (Fm.poss .c a) := lift1 (show B _ from .basic (.bt a.neg)) (by
      intro v; simp [Fm.poss]; grind)
    exact ent_trans start (.basic (.be a))

theorem move_into (d : Domain) (a b : Fm) :
    Ent (a.and (Fm.poss d b)) (Fm.poss d (b.and (Fm.poss (rev d) a))) := by
  have both : Ent (a.and (Fm.poss d b)) ((Fm.box d (Fm.poss (rev d) a)).and (Fm.poss d b)) :=
    lift1 (unit d a) (by intro v; simp; grind)
  exact ent_trans both (ent_trans (box_dia_mix d _ _) (dia_mono d (ent_bool (by intro v; simp; grind))))

theorem strip_diamond (d : Domain) {a} (yes : Cons (Fm.poss d a)) : Cons a := by
  intro bad
  exact yes (.mp (.gen d bad) into_double)

theorem consistent_swap (d : Domain) (a b : Fm) :
    Cons (a.and (Fm.poss d b)) ↔ Cons (b.and (Fm.poss (rev d) a)) := by
  have one (d : Domain) (a b : Fm) (p : Cons (a.and (Fm.poss d b))) :=
    strip_diamond d (cons_of_ent p (move_into d a b))
  exact ⟨one d a b,fun yes => rev_rev d ▸ one (rev d) b a yes⟩

theorem cons_entwise {a b} (eq : ∀v,boolRead v a ↔ boolRead v b) : Cons a ↔ Cons b :=
  ⟨fun s=>cons_of_ent s (ent_bool (fun v=>(eq v).1)),fun s=>cons_of_ent s (ent_bool (fun v=>(eq v).2))⟩

/-- Finite positive path with arbitrary propositional/modal constraints at
every intermediate vertex, and an actual terminal request. -/
inductive Req where
  | stop : Fm → Req
  | step : Fm → Domain → Req → Req

namespace Req
def form : Req → Fm
  | .stop a => a
  | .step b d r => b.and (Fm.poss d r.form)
def tagged (n : Nat) : Req → Fm
  | .stop a => a.and (name n)
  | .step b d r => b.and (Fm.poss d (r.tagged n))
def erase_tag (r : Req) (n) : Ent (r.tagged n) r.form := by
  induction r with
  | stop a => exact ent_bool (fun _ h=>h.1)
  | step b d r ih => exact lift1 (dia_mono d ih) (by intro v; simp [tagged,form]; grind)

def maxAtom : Fm → Nat
  | .atom n => n
  | .neg a | .box _ a => maxAtom a
  | .and a b => max (maxAtom a) (maxAtom b)

theorem fresh_after (a : Fm) {n} (large : maxAtom a < n) : ¬a.mentions n := by
  induction a with
  | atom k => change k<n at large; exact Nat.ne_of_lt large
  | neg _ ih | box _ _ ih => exact ih large
  | and a b ia ib =>
    change max (maxAtom a) (maxAtom b)<n at large
    exact fun e=>e.elim (ia (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) large)) (ib (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) large))

/-- The local original IRR rule is strong enough to place a fresh name
at the END of ANY guarded zigzag. Move all intermediate constraints into
the endpoint along their converse modalities, apply plain IRR once, and
move the very same constraints back. No strengthened nested IRR rule. -/
theorem name_under (r : Req) (b : Fm) (ok : Cons (b.and r.form)) :
    ∃n,Cons (b.and (r.tagged n)) := by
  induction r generalizing b with
  | stop a =>
    let c := b.and a
    let n := maxAtom c + 1
    have z := consistent_name c n (fresh_after c (Nat.lt_succ_self _)) ok
    exact ⟨n,cons_of_ent z (ent_bool (by intro v; simp [c,tagged,name]; grind))⟩
  | step a d r ih =>
    let c := b.and a
    have begin' : Cons (c.and (Fm.poss d r.form)) := cons_of_ent ok (ent_bool (by intro v; simp [c,form]; grind))
    have turn := (consistent_swap d c r.form).1 begin'
    have inside : Cons ((Fm.poss (rev d) c).and r.form) :=
      cons_of_ent turn (ent_bool (by intro v; simp; grind))
    obtain ⟨n,named⟩ := ih _ inside
    have back : Cons ((r.tagged n).and (Fm.poss (rev d) c)) :=
      cons_of_ent named (ent_bool (by intro v; simp; grind))
    exact ⟨n,cons_of_ent ((consistent_swap d c _).2 back) (ent_bool (by intro v; simp [c,tagged]; grind))⟩

def encode : Req → Form
  | .stop a => .neg a.code
  | .step b d r => .conj (d.modal b.code) r.encode

def decode : Form → Req
  | .neg z => .stop (Fm.decode z)
  | .conj (.future f) g => .step (Fm.decode f) .f (decode g)
  | .conj (.past f) g => .step (Fm.decode f) .p (decode g)
  | .conj (.dia f) g => .step (Fm.decode f) .c (decode g)
  | _ => .stop Fm.bot

theorem decode_encode (r : Req) : decode r.encode=r := by
  induction r with
  | stop _ => exact congrArg stop (Fm.decode_code _)
  | step b d r ih => cases d <;> simp [encode,decode,Domain.modal,Fm.decode_code,ih]

def atNat (n : Nat) := decode (formulaAt n)
theorem atNat_onto (r : Req) : ∃n,atNat n=r := by
  obtain ⟨n,eq⟩ := formulaAt_surjective r.encode
  exact ⟨n,(congrArg decode eq).trans (decode_encode r)⟩

end Req
end Ockhamist.Native

