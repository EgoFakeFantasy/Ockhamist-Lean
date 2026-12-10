import Ockhamist.Reynolds

namespace Ockhamist.FO
set_option linter.checkUnivs false
universe u v

/-- Two finite variable contexts, one for time, one for histories.
No sort of all subsets/history comprehension is present. -/
inductive Formula : Nat → Nat → Type where
  | lt {m h} : Fin m → Fin m → Formula m h
  | eqT {m h} : Fin m → Fin m → Formula m h
  | eqH {m h} : Fin h → Fin h → Formula m h
  | inc {m h} : Fin m → Fin h → Formula m h
  | atom {m h} : Nat → Fin m → Formula m h
  | bot {m h} : Formula m h
  | neg {m h} : Formula m h → Formula m h
  | and {m h} : Formula m h → Formula m h → Formula m h
  | someT {m h} : Formula (m+1) h → Formula m h
  | someH {m h} : Formula m (h+1) → Formula m h

/-- This is a presentation for a *bundle*. Only displayed history objects
are designated. First-order comparable-maximality makes every such object an
actual maximal chain, but it does NOT turn the presentation into a full one. -/
structure Presentation where
  tree : Tree.{u}
  H : Type v
  val : Nat → tree.Moment → Prop
  incidence : tree.Moment → H → Prop
  chain : ∀ b, tree.Chain (fun x => incidence x b)
  maximal : ∀ b x, (∀ y, incidence y b → x = y ∨ tree.lt x y ∨ tree.lt y x) → incidence x b
  cover : ∀ x, ∃ b, incidence x b
  extensional : ∀ b c, (∀ x, incidence x b ↔ incidence x c) → b = c

def Presentation.history (P : Presentation) (b : P.H) : P.tree.Hist :=
  ⟨fun x => P.incidence x b, P.chain b,fun _k ch sub x hx =>
    P.maximal b x (fun y hy => ch hx (sub y hy))⟩

theorem Presentation.history_inj (P : Presentation) {b c : P.H}
    (e : P.history b = P.history c) : b = c :=
  P.extensional b c (fun x => Iff.of_eq (congrArg (fun k : P.tree.Hist => k.val x) e))

def Presentation.model (P : Presentation) : Model where
  tree := P.tree
  val := P.val
  allowed h := ∃ b, P.history b = h
  covering x := by obtain ⟨b,bx⟩ := P.cover x; exact ⟨P.history b,⟨b,rfl⟩,bx⟩

def Presentation.occ (P : Presentation) (x : P.tree.Moment) (b : P.H)
    (h : P.incidence x b) : Occ P.model := ⟨x,P.history b,⟨b,rfl⟩,h⟩

theorem Presentation.onto_occ (P : Presentation) (p : Occ P.model) :
    ∃ (b : P.H) (h : P.incidence p.x b), P.occ p.x b h = p := by
  obtain ⟨b,eq⟩ := p.allowed
  have inb : (P.history b).val p.x := eq ▸ p.through
  exact ⟨b,inb,eq_of_occ rfl eq⟩

def assign {X : Type u} {n} (x : X) (xs : Fin n → X) : Fin (n+1) → X := Fin.cases x xs

def Realize (P : Presentation) : {m h : Nat} → Formula m h →
    (Fin m → P.tree.Moment) → (Fin h → P.H) → Prop
  | _,_,.lt i j, t,_ => P.tree.lt (t i) (t j)
  | _,_,.eqT i j,t,_ => t i = t j
  | _,_,.eqH i j,_,b => b i = b j
  | _,_,.inc i j,t,b => P.incidence (t i) (b j)
  | _,_,.atom n i,t,_ => P.val n (t i)
  | _,_,.bot,_,_ => False
  | _,_,.neg f,t,b => ¬ Realize P f t b
  | _,_,.and f g,t,b => Realize P f t b ∧ Realize P g t b
  | _,_,.someT f,t,b => ∃ x, Realize P f (assign x t) b
  | _,_,.someH f,t,b => ∃ h, Realize P f t (assign h b)

def translate : Form → {m h : Nat} → Fin m → Fin h → Formula m h
  | .atom n,_,_,x,_ => .atom n x
  | .bot,_,_,_,_ => .bot
  | .neg a,_,_,x,b => .neg (translate a x b)
  | .conj a c,_,_,x,b => .and (translate a x b) (translate c x b)
  | .future a,_,_,x,b => .someT (.and (.lt x.succ 0) (.and (.inc 0 b) (translate a 0 b)))
  | .past a,_,_,x,b => .someT (.and (.lt 0 x.succ) (.and (.inc 0 b) (translate a 0 b)))
  | .dia a,_,_,x,_ => .someH (.and (.inc x 0) (translate a x 0))

/-- Semantic truth lemma for the standard translation with actual designated
incidence and arbitrary assignments of the two finite variable contexts. -/
theorem translate_spec (P : Presentation) (a : Form) {m h : Nat} (x : Fin m) (k : Fin h)
    (t : Fin m → P.tree.Moment) (b : Fin h → P.H) (leg : P.incidence (t x) (b k)) :
    Realize P (translate a x k) t b ↔ Holds P.model a (P.occ (t x) (b k) leg) := by
  induction a generalizing m h with
  | atom _ | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih x k t b leg)
  | conj _ _ ia ib => exact and_congr (ia x k t b leg) (ib x k t b leg)
  | future a ih =>
    constructor
    · rintro ⟨y,xy,by',ya⟩
      exact ⟨P.occ y (b k) by',⟨rfl,xy⟩,(ih 0 k (assign y t) b by').1 ya⟩
    · rintro ⟨q,pq,qa⟩
      have hit : (P.history (b k)).val q.x := (show P.history (b k) = q.h from pq.1) ▸ q.through
      have eq := eq_of_occ (p:=P.occ q.x (b k) hit) (q:=q) rfl pq.1
      exact ⟨q.x,pq.2,hit,(ih 0 k (assign q.x t) b hit).2 (show Holds P.model a (P.occ q.x (b k) hit) from (Iff.of_eq (congrArg (Holds P.model a) eq)).2 qa)⟩
  | past a ih =>
    constructor
    · rintro ⟨y,yx,by',ya⟩
      exact ⟨P.occ y (b k) by',⟨rfl,yx⟩,(ih 0 k (assign y t) b by').1 ya⟩
    · rintro ⟨q,qp,qa⟩
      have hit : (P.history (b k)).val q.x := (show q.h = P.history (b k) from qp.1) ▸ q.through
      have eq := eq_of_occ (p:=P.occ q.x (b k) hit) (q:=q) rfl qp.1.symm
      exact ⟨q.x,qp.2,hit,(ih 0 k (assign q.x t) b hit).2 (show Holds P.model a (P.occ q.x (b k) hit) from (Iff.of_eq (congrArg (Holds P.model a) eq)).2 qa)⟩
  | dia a ih =>
    constructor
    · rintro ⟨j,hit,ja⟩
      exact ⟨P.occ (t x) j hit,rfl,(ih x 0 t (assign j b) hit).1 ja⟩
    · rintro ⟨q,pq,qa⟩
      obtain ⟨j,hit,eq⟩ := P.onto_occ q
      have xx : t x = q.x := pq
      have hit' : P.incidence (t x) j := xx.symm ▸ hit
      have e : P.occ (t x) j hit' = q := eq_of_occ xx (congrArg (fun w : Occ P.model => w.h) eq : P.history j = q.h)
      exact ⟨j,hit',(ih x 0 t (assign j b) hit').2 (show Holds P.model a (P.occ (t x) j hit') from e ▸ qa)⟩

end Ockhamist.FO

