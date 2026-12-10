import Ockhamist.Sound

/-! Native printed syntax. Reynolds (2003), printed p.357 §2:
an atom, negation, conjunction, G, H, or historical necessity.
No primitive existential modalities and no bottom constructor. -/
namespace Ockhamist.Native
universe u

inductive Fm where
  | atom : Nat → Fm
  | neg : Fm → Fm
  | and : Fm → Fm → Fm
  | box : Domain → Fm → Fm

namespace Fm
def bot := and (atom 0) (neg (atom 0))
def imp (a b : Fm) := neg (and a (neg b))
def disj (a b : Fm) := neg (and (neg a) (neg b))
def poss (d : Domain) (a : Fm) := neg (box d (neg a))
def allOf : List Fm → Fm
  | [] => neg bot
  | a::s => and a (allOf s)
def gle (a : Fm) := and a (box .f a)
def hle (a : Fm) := and a (box .p a)
def glob (a : Fm) := hle (box .c (gle (box .c a)))

def tr : Fm → Form
  | atom n => .atom n
  | neg a => .neg a.tr
  | and a b => .conj a.tr b.tr
  | box d a => Form.boxD d a.tr

def mentions (n : Nat) : Fm → Prop
  | atom k => k=n
  | neg a | box _ a => a.mentions n
  | and a b => a.mentions n ∨ b.mentions n

/-- A PURELY syntactic encoding for the enumeration, never used to
translate truth; a raw Form.future in this codec stands for the symbol G. -/
def code : Fm → Form
  | atom n => .atom n
  | neg a => .neg a.code
  | and a b => .conj a.code b.code
  | box .f a => .future a.code
  | box .p a => .past a.code
  | box .c a => .dia a.code
def decode : Form → Fm
  | .atom n => atom n
  | .bot => bot
  | .neg a => neg (decode a)
  | .conj a b => and (decode a) (decode b)
  | .future a => box .f (decode a)
  | .past a => box .p (decode a)
  | .dia a => box .c (decode a)
theorem decode_code (a : Fm) : decode a.code=a := by
  induction a with
  | atom n => rfl
  | neg a ih => exact congrArg neg ih
  | and a b ih ik => simp [code,decode,ih,ik]
  | box d a ih => cases d <;> exact congrArg _ ih

def nameAt (n : Nat) := decode (formulaAt n)
theorem nameAt_onto (a : Fm) : ∃n,nameAt n=a := by
  obtain ⟨n,eq⟩ := formulaAt_surjective a.code
  exact ⟨n,(congrArg decode eq).trans (decode_code a)⟩

def quote : Form → Fm
  | .atom n => atom n | .bot => bot | .neg a => neg (quote a)
  | .conj a b => and (quote a) (quote b)
  | .future a => poss .f (quote a) | .past a => poss .p (quote a) | .dia a => poss .c (quote a)

end Fm

abbrev Sat {M : Model} (a : Fm) (p : Occ M) := Holds M a.tr p

theorem sat_poss {M : Model} (d : Domain) (a : Fm) (p : Occ M) :
    Sat (Fm.poss d a) p ↔ ∃q,d.reach p q ∧ Sat a q := by
  change (¬Holds M (Form.boxD d (.neg a.tr)) p) ↔ _
  rw [holds_boxD]
  constructor
  · intro n; exact Classical.byContradiction (fun no => n (fun q pq yes => no ⟨q,pq,yes⟩))
  · rintro ⟨q,pq,yes⟩ no; exact no q pq yes

theorem sat_all {M : Model} (L : List Fm) (p : Occ M) :
    Sat (Fm.allOf L) p ↔ ∀a,a∈L → Sat a p := by
  induction L with
  | nil =>
    constructor
    · intro _ a ha; cases ha
    · intro _; exact fun h=>h.2 h.1
  | cons a L ih =>
    change (Sat a p ∧ Sat (Fm.allOf L) p) ↔ _
    rw [ih,List.forall_mem_cons]

theorem sat_quote {M : Model} (f : Form) (p : Occ M) : Sat (Fm.quote f) p ↔ Holds M f p := by
  induction f generalizing p with
  | atom _ => exact Iff.rfl
  | bot => exact ⟨fun x=>x.2 x.1,False.elim⟩
  | neg a h => exact not_congr (h p)
  | conj a b h k => exact and_congr (h p) (k p)
  | future a h | past a h | dia a h =>
    apply (sat_poss _ _ p).trans _
    exact ⟨fun ⟨q,pq,y⟩=>⟨q,pq,(h q).1 y⟩,fun ⟨q,pq,y⟩=>⟨q,pq,(h q).2 y⟩⟩

theorem sat_glob {M : Model} (a : Fm) (p : Occ M) : Sat a.glob p ↔ ∀q : Occ M,Sat a q :=
  Reynolds.glob_spec p a.tr

def nativePattern : Reynolds.Pattern → (Nat→Fm) → Fm
  | .var i,σ => σ i
  | .bot,_ => Fm.bot
  | .neg a,σ => .neg (nativePattern a σ)
  | .and a b,σ => .and (nativePattern a σ) (nativePattern b σ)
theorem pat_sat {M : Model} (b : Reynolds.Pattern) (σ : Nat → Fm) (p : Occ M) :
    Sat (nativePattern b σ) p ↔ b.eval (fun i=>Sat (σ i) p) := by
  induction b with
  | var _ => exact Iff.rfl
  | bot => exact ⟨fun x=>x.2 x.1,False.elim⟩
  | neg _ ih => exact not_congr ih
  | and _ _ ih ik => exact and_congr ih ik

structure NativeCycle where
  size : Nat
  pos : 0<size
  param : Fin size → Fm

namespace NativeCycle
def next (c : NativeCycle) (j : Fin c.size) : Fin c.size := ⟨(j.val+1)%c.size,Nat.mod_lt _ c.pos⟩
def label (c : NativeCycle) (j : Fin c.size) := Fm.poss .c (c.param j)
def menu (c : NativeCycle) (sw : Bool) := Fm.allOf ((List.finRange c.size).map (fun j =>
  (c.label j).imp (if sw then Fm.poss .c (Fm.poss .f (c.label (c.next j)))
                        else Fm.poss .f (c.label (c.next j)))))
def schema (c : NativeCycle) := (Fm.box .c (c.menu true).gle).imp (Fm.poss .c (c.menu false).gle)
def comp (c : NativeCycle) : Cycle := ⟨c.size,c.pos,fun i=>(c.param i).tr⟩
def quote (c : Cycle) : NativeCycle := ⟨c.size,c.positive,fun i=>Fm.quote (c.param i)⟩
end NativeCycle

inductive Base : Fm → Prop where
  | taut (p : Reynolds.Pattern) (σ : Nat→Fm) (h : ∀v,p.eval v) : Base (nativePattern p σ)
  | l1 (v : Reynolds.TimeDir) (a b : Fm) : Base ((Fm.box v.d (a.imp b)).imp ((Fm.box v.d a).imp (Fm.box v.d b)))
  | l2 (a : Fm) : Base ((Fm.box .f a).imp (Fm.box .f (Fm.box .f a)))
  | l3 (v : Reynolds.TimeDir) (a : Fm) : Base (a.imp (Fm.box v.d (Fm.poss v.flip.d a)))
  | l4 (v : Reynolds.TimeDir) (a b : Fm) : Base (((Fm.poss v.d a).and (Fm.poss v.d b)).imp
      ((Fm.poss v.d (a.and b)).disj ((Fm.poss v.d (a.and (Fm.poss v.d b))).disj (Fm.poss v.d (b.and (Fm.poss v.d a)))) ))
  | bk (a b : Fm) : Base ((Fm.box .c (a.imp b)).imp ((Fm.box .c a).imp (Fm.box .c b)))
  | bt (a : Fm) : Base ((Fm.box .c a).imp a)
  | be (a : Fm) : Base ((Fm.poss .c a).imp (Fm.box .c (Fm.poss .c a)))
  | hn (a : Fm) : Base ((Fm.poss .p a).imp (Fm.box .c (Fm.poss .p (Fm.poss .c a))))
  | mb : Base ((Fm.box .f Fm.bot).imp (Fm.box .c (Fm.box .f Fm.bot)))
  | anf (n : Nat) : Base ((Fm.atom n).imp (Fm.box .c (.atom n)))

inductive Derives (withLC : Bool) : Fm → Prop where
  | basic {a} : Base a → Derives withLC a
  | lc (h : withLC=true) (c : NativeCycle) : Derives withLC c.schema
  | mp {a b} : Derives withLC a → Derives withLC (a.imp b) → Derives withLC b
  | gen (d : Domain) {a} : Derives withLC a → Derives withLC (Fm.box d a)
  | irr (n : Nat) {a} : (¬ a.mentions n) → Derives withLC (((Fm.atom n).and (Fm.box .p (.neg (.atom n)))).imp a) →
      Derives withLC a
abbrev B := Derives false
abbrev R := Derives true
def BundledComplete.{v} := ∀a : Fm,¬B (.neg a) → ∃(M : Model.{v}) (p : Occ M), Sat a p

end Ockhamist.Native

