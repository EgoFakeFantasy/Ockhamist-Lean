import Ockhamist.ZeroSlice

/-! Semantic regression: a legal covering bundle of genuine maximal chains is
not necessarily full; history possibility and a future witness cannot be split.
The trees and maximalities are internal, not external fixtures. -/
namespace Ockhamist.Regression
namespace Comb

inductive Point where | spine : Nat → Point | exit : Nat → Point
deriving DecidableEq

def before : Point → Point → Prop
  | .spine i,.spine j => i < j
  | .spine i,.exit j => i ≤ j
  | _,_ => False

def tree : Tree where
  Moment := Point
  lt := before
  irrefl := by intro x; cases x <;> simp [before]
  trans := by intro x y z; cases x <;> cases y <;> cases z <;> simp [before] <;> omega
  commonPast := by
    intro x y; refine ⟨.spine 0,?_,?_⟩
    · cases x <;> simp [before] <;> omega
    · cases y <;> simp [before] <;> omega
  pastLinear := by intro x y z; cases x <;> cases y <;> cases z <;> simp [before] <;> omega

def toothP (n : Nat) : Point → Prop
  | .spine k => k ≤ n
  | .exit k => k = n

def spineP : Point → Prop
  | .spine _ => True
  | .exit _ => False

def tooth (n : Nat) : tree.Hist := by
  refine ⟨toothP n,?_,?_⟩
  · intro x y hx hy; cases x <;> cases y <;> simp [toothP,tree,before] at * <;> omega
  · intro k ck inc x hx
    have hn : k (.exit n) := inc _ rfl
    have cmp := ck hx hn
    cases x <;> simp [toothP,tree,before] at cmp ⊢ <;> omega

def spine : tree.Hist := by
  refine ⟨spineP,?_,?_⟩
  · intro x y hx hy; cases x <;> cases y <;> simp [spineP,tree,before] at * <;> omega
  · intro k ck inc x hx
    cases x with
    | spine j => trivial
    | exit j =>
      have hy : k (.spine (j+1)) := inc _ True.intro
      have cmp := ck hx hy
      simp [tree,before] at cmp; omega

def isExit : Point → Prop | .spine _ => False | .exit _ => True

def bundle : Model where
  tree := tree
  val _ := isExit
  allowed h := ∃ n, h.val (.exit n)
  covering := by
    intro x
    cases (show Point from x) with
    | spine n => exact ⟨tooth n,⟨n,rfl⟩,Nat.le_refl n⟩
    | exit n => exact ⟨tooth n,⟨n,rfl⟩,rfl⟩

def full : Model where
  tree := tree
  val _ := isExit
  allowed _ := True
  covering := by
    intro x
    obtain ⟨h,_,hx⟩ := bundle.covering x
    exact ⟨h,True.intro,hx⟩

theorem full_is_full : full.Full := fun _ => True.intro

theorem bundle_not_full : ¬ bundle.Full := by
  intro h
  obtain ⟨n,no⟩ := h spine
  exact no

def comparison : Form := Form.boxD .c (.future (.atom 0))

def bundleRoot : Occ bundle := ⟨.spine 0,tooth 0,⟨0,rfl⟩,Nat.le_refl 0⟩
def fullRoot : Occ full := ⟨.spine 0,spine,True.intro,True.intro⟩

theorem bundle_yes : Holds bundle comparison bundleRoot := by
  apply (holds_boxD bundleRoot .c _).2
  intro q qp
  obtain ⟨n,hx⟩ := q.allowed
  let r : Occ bundle := ⟨.exit n,q.h,q.allowed,hx⟩
  refine ⟨r,⟨rfl,?_⟩,True.intro⟩
  exact (show Point.spine 0 = q.x from qp) ▸ Nat.zero_le n

theorem full_no : ¬ Holds full comparison fullRoot := by
  intro h
  obtain ⟨r,pr,ra⟩ := (holds_boxD fullRoot .c _).1 h fullRoot rfl
  have eq : spine = r.h := pr.1
  have onSpine : spineP r.x := (show spine.val r.x from eq.symm ▸ r.through)
  change isExit r.x at ra
  rcases r with ⟨x,_,_,_⟩; cases x <;> first | exact ra | exact onSpine

theorem distinguishing_formula : (¬ bundle.Full) ∧ full.Full ∧
    Holds bundle comparison bundleRoot ∧ ¬ Holds full comparison fullRoot :=
  ⟨bundle_not_full,full_is_full,bundle_yes,full_no⟩

end Comb

namespace Fork
inductive Point where | root | left | right
deriving DecidableEq

def before : Point → Point → Prop
  | .root,.left | .root,.right => True
  | _,_ => False

def tree : Tree where
  Moment := Point
  lt := before
  irrefl := by intro x; cases x <;> simp [before]
  trans := by intro x y z; cases x <;> cases y <;> cases z <;> simp [before]
  commonPast := by
    intro x y; refine ⟨.root,?_,?_⟩
    · cases x <;> simp [before]
    · cases y <;> simp [before]
  pastLinear := by intro x y z; cases x <;> cases y <;> cases z <;> simp [before]

def lP (x : Point) := x ≠ .right
def rP (x : Point) := x ≠ .left

def l : tree.Hist := by
  refine ⟨lP,?_,?_⟩
  · intro x y hx hy; cases x <;> cases y <;> simp [tree,lP,before] at *
  · intro k chain inc x hx; cases x <;> simp [lP]
    have := chain hx (inc .left (by intro e; cases e))
    simp [tree,before] at this

def r : tree.Hist := by
  refine ⟨rP,?_,?_⟩
  · intro x y hx hy; cases x <;> cases y <;> simp [tree,rP,before] at *
  · intro k chain inc x hx; cases x <;> simp [rP]
    have := chain hx (inc .right (by intro e; cases e))
    simp [tree,before] at this

def full : Model where
  tree := tree
  val _ x := x = .left
  allowed _ := True
  covering := by
    intro x; cases (show Point from x) with
    | root => exact ⟨l,True.intro,by intro e; cases e⟩
    | left => exact ⟨l,True.intro,by intro e; cases e⟩
    | right => exact ⟨r,True.intro,by intro e; cases e⟩

def a : Form := .atom 0
def chi : Form := .neg (.anyTime a)
def x : Occ full := ⟨.root,l,True.intro,by intro e; cases e⟩
def other : Occ full := ⟨.root,r,True.intro,by intro e; cases e⟩
def target : Occ full := ⟨.left,l,True.intro,by intro e; cases e⟩

theorem separate_yes_combined_no :
    Holds full (.dia chi) x ∧ Holds full (.dia (.future a)) x ∧
    ¬ Holds full (.guard chi a) x := by
  refine ⟨⟨other,rfl,?_⟩,⟨x,rfl,target,⟨rfl,True.intro⟩,rfl⟩,?_⟩
  · intro h
    obtain ⟨z,hz,za⟩ := (anyTime_iff a).1 h
    have eq : r = z.h := hz
    have rl : rP z.x := (show r.val z.x from eq.symm ▸ z.through)
    exact rl za
  · rintro ⟨_,_,z,_,hz,za⟩
    exact hz ((anyTime_iff a).2 ⟨z,rfl,za⟩)

end Fork
end Ockhamist.Regression

