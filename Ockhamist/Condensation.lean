import Ockhamist.ZeroSlice

namespace Ockhamist.Canonical

def pos {M : Model} (x : M.tree.Moment) (f : Form) :=
  ∃ p : Occ M, p.x = x ∧ Holds M f p

def ColourEq {M : Model} (x y : M.tree.Moment) :=
  ∀ a, pos (M:=M) x a ↔ pos (M:=M) y a

theorem ColourEq.refl {M : Model} (x : M.tree.Moment) : ColourEq (M:=M) x x := fun _ => Iff.rfl
theorem ColourEq.symm {M : Model} {x y : M.tree.Moment} (a : ColourEq (M:=M) x y) :
    ColourEq (M:=M) y x := fun f => (a f).symm
theorem ColourEq.trans {M : Model} {x y z : M.tree.Moment}
    (a : ColourEq (M:=M) x y) (b : ColourEq (M:=M) y z) : ColourEq (M:=M) x z :=
  fun f => (a f).trans (b f)

theorem dia_pos {M : Model} (p : Occ M) (a : Form) : Holds M (.dia a) p ↔ pos p.x a :=
  ⟨fun ⟨q,h,g⟩ => ⟨q,h.symm,g⟩,fun ⟨q,h,g⟩ => ⟨q,h.symm,g⟩⟩

theorem type_colour {M : Model} {p q : Occ M} (t : SameType p q) : ColourEq p.x q.x :=
  fun a => (dia_pos p a).symm.trans ((t (.dia a)).trans (dia_pos q a))

theorem realize_colour {M : Model} (sat : DomainSaturated M) (p : Occ M) (y : M.tree.Moment)
    (h : ColourEq p.x y) : ∃ q : Occ M, q.x = y ∧ SameType q p := by
  obtain ⟨k,hk,yk⟩ := M.covering y
  let v : Occ M := ⟨y,k,hk,yk⟩
  obtain ⟨q,vq,qt⟩ := (exact_image sat .c v (theory p)).1 (fun a pa =>
    (dia_pos v a).2 ((h a).1 ⟨p,rfl,pa⟩))
  exact ⟨q,vq.symm,(theory_eq_iff q p).1 qt⟩

def Before {M : Model} (x y : M.tree.Moment) := ∃ p q : Occ M,
  ColourEq x p.x ∧ p.later q ∧ ColourEq q.x y

/-- A strict colour predecessor is realized on *any* designated history
through any point of the target colour, by exact C/P and maximality. -/
theorem before_ancestor {M : Model} (sat : DomainSaturated M) (t : Occ M)
    (x : M.tree.Moment) (A : Before x t.x) :
    ∃ a : Occ M, a.later t ∧ ColourEq x a.x := by
  obtain ⟨p,q,xp,pq,qt⟩ := A
  obtain ⟨r,rt,rq⟩ := realize_colour sat q t.x qt
  obtain ⟨u,ur,up⟩ := (exact_image sat .p r (theory p)).1
    (fun f pf => (rq (.past f)).2 ⟨p,pq,pf⟩)
  have e : M.tree.lt u.x t.x := rt ▸ ur.2
  let a : Occ M := ⟨u.x,t.h,t.allowed,ancestor_mem t.h e t.through⟩
  exact ⟨a,⟨rfl,e⟩,xp.trans (type_colour (p:=p) (q:=u) ((theory_eq_iff p u).1 up.symm))⟩

theorem before_trans {M : Model} (sat : DomainSaturated M) {x y z : M.tree.Moment}
    (a : Before (M:=M) x y) (b : Before (M:=M) y z) : Before (M:=M) x z := by
  obtain ⟨u,v,yu,uv,vz⟩ := b
  obtain ⟨p,q,xp,pq,qy⟩ := a
  obtain ⟨w,wu,xw⟩ := before_ancestor sat u x ⟨p,q,xp,pq,qy.trans yu⟩
  exact ⟨w,v,xw,later_trans wu uv,vz⟩

def Pre {M : Model} (x y : M.tree.Moment) := ColourEq (M:=M) x y ∨ Before (M:=M) x y

theorem pre_before {M : Model} (sat : DomainSaturated M) {x y z : M.tree.Moment}
    (h : Pre (M:=M) x y) (b : Before (M:=M) y z) : Before (M:=M) x z := by
  rcases h with eq | a
  · obtain ⟨u,v,yu,uv,vz⟩ := b
    exact ⟨u,v,eq.trans yu,uv,vz⟩
  · exact before_trans sat a b

theorem before_pre {M : Model} (sat : DomainSaturated M) {x y z : M.tree.Moment}
    (a : Before (M:=M) x y) (h : Pre (M:=M) y z) : Before (M:=M) x z := by
  rcases h with eq | b
  · obtain ⟨u,v,xu,uv,vy⟩ := a
    exact ⟨u,v,xu,uv,vy.trans eq⟩
  · exact before_trans sat a b

theorem pre_trans {M : Model} (sat : DomainSaturated M) {x y z : M.tree.Moment}
    (a : Pre (M:=M) x y) (b : Pre (M:=M) y z) : Pre (M:=M) x z := by
  rcases a with e | a
  · rcases b with e' | b; exact Or.inl (e.trans e'); exact Or.inr (pre_before sat (Or.inl e) b)
  · exact Or.inr (before_pre sat a b)

/-- Realized principal ideals represent exactly the SCC quotient of the
colour preorder. Non-principal arbitrary subsets are NOT nodes. -/
def Node (M : Model) := {s : M.tree.Moment → Prop // ∃ x, s = fun y => Pre (M:=M) y x}

def node {M : Model} (x : M.tree.Moment) : Node M := ⟨fun y => Pre (M:=M) y x,x,rfl⟩

def Sub {M : Model} (A B : Node M) := ∀ x, A.val x → B.val x

def Strict {M : Model} (A B : Node M) := Sub A B ∧ ¬ Sub B A

theorem sub_iff {M : Model} (sat : DomainSaturated M) {x y : M.tree.Moment} :
    Sub (node (M:=M) x) (node y) ↔ Pre (M:=M) x y :=
  ⟨fun h => h x (Or.inl (ColourEq.refl x)),fun h _ z => pre_trans sat z h⟩

theorem node_iff {M : Model} (sat : DomainSaturated M) {x y : M.tree.Moment} :
    node (M:=M) x = node y ↔ Pre (M:=M) x y ∧ Pre (M:=M) y x := by
  constructor
  · intro e
    exact ⟨(sub_iff sat).1 (e ▸ (fun _ h => h : Sub (node (M:=M) y) (node y))),
      (sub_iff sat).1 (e ▸ (fun _ h => h : Sub (node (M:=M) y) (node y)))⟩
  · rintro ⟨l,r⟩
    exact Subtype.ext (funext (fun a => propext ⟨(sub_iff sat).2 l a,(sub_iff sat).2 r a⟩))

theorem node_colour {M : Model} (sat : DomainSaturated M) {x y : M.tree.Moment}
    (h : ColourEq (M:=M) x y) : node (M:=M) x = node y :=
  (node_iff sat).2 ⟨Or.inl h,Or.inl h.symm⟩

theorem edge_sub {M : Model} (sat : DomainSaturated M) {p q : Occ M} (pq : p.later q) :
    Sub (node p.x) (node q.x) := (sub_iff sat).2 (Or.inr ⟨p,q,ColourEq.refl _,pq,ColourEq.refl _⟩)

def comp {M : Model} (h : M.tree.Hist) : Form → Prop :=
  fun a => ∃ p : Occ M, p.h = h ∧ Holds M (.anyTime a) p

theorem comp_idx {M : Model} (p : Occ M) : comp p.h = (idx p).val :=
  funext fun a => propext ⟨fun ⟨_r,rp,ar⟩ => (anyTime_history_constant rp a).1 ar,
    fun h => ⟨p,rfl,h⟩⟩

theorem comp_eq_idx {M : Model} (p q : Occ M) : comp p.h = comp q.h ↔ idx p = idx q := by
  rw [comp_idx p,comp_idx q]
  exact ⟨Subtype.ext, congrArg Subtype.val⟩

def spectrum {M : Model} (sat : DomainSaturated M) : Spectrum M where
  Node := Node M
  Component := Form → Prop
  lt := Strict
  trans h k := ⟨fun x hx => k.1 x (h.1 x hx),fun back => h.2 (fun x hx => back x (k.1 x hx))⟩
  irrefl D h := h.2 h.1
  node := node
  component := comp
  time_mono {p q} pq := by
    classical
    have a := edge_sub sat pq
    by_cases b : Sub (node q.x) (node p.x)
    · exact Or.inl ((node_iff sat).2 ⟨(sub_iff sat).1 a,(sub_iff sat).1 b⟩)
    · exact Or.inr ⟨a,b⟩
  ancestor p D l := by
    obtain ⟨d,ed⟩ := D.property
    have e : D = node d := Subtype.ext ed
    subst D
    have pr := (sub_iff sat).1 l.1
    rcases pr with eq | a
    · exact (l.2 ((sub_iff sat).2 (Or.inl eq.symm))).elim
    · obtain ⟨r,rp,dr⟩ := before_ancestor sat p d a
      exact ⟨r,(node_colour sat dr).symm,congrArg comp rp.1⟩
  order_image p q same lt := by
    obtain ⟨r,pr,rq⟩ := idx_image sat ((comp_eq_idx q p).1 same.symm) (show q.h = q.h from rfl)
    have eq := node_colour sat (type_colour rq)
    rcases compare_hist' pr with e | a | b
    · have nr : node p.x = node q.x := (congrArg node e).trans eq
      exact (lt.2 (nr ▸ (fun _ h => h : Sub (node q.x) (node q.x)))).elim
    · exact ⟨r,a,rq⟩
    · exact (lt.2 (eq ▸ edge_sub sat b)).elim
where
  compare_hist' {p q : Occ M} (h : p.h = q.h) :
      p.x = q.x ∨ p.later q ∨ q.later p := by
    rcases p.h.property.1 p.through (h ▸ q.through) with e | f | b
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨h,f⟩)
    · exact Or.inr (Or.inr ⟨h.symm,b⟩)

/-- The exact access contract used by FI291.1 follows already by moving
a genuine predecessor backwards on the target history, and then switching
histories at the given current colour. No initial SCC is postulated. -/
theorem cyclic_kernel {M : Model} (sat : DomainSaturated M) (d : M.tree.Moment)
    (cyclic : Before (M:=M) d d) : KernelAccess (spectrum sat) (node d) := by
  intro p t pd td
  have pred : Before p.x t.x := before_pre sat (pre_before sat ((node_iff sat).1 pd).1 cyclic)
    ((node_iff sat).1 td).2
  obtain ⟨a,at',pa⟩ := before_ancestor sat t p.x pred
  obtain ⟨k,kp,ka⟩ := realize_colour sat a p.x pa.symm
  obtain ⟨r,kr,rt⟩ := (exact_image sat .f k (theory t)).1
    (fun f tf => (ka (.future f)).2 ⟨t,at',tf⟩)
  have hrt := (theory_eq_iff r t).1 rt
  exact ⟨k,r,kp.symm,kr,(comp_eq_idx r t).2
    (Subtype.ext (funext fun f => propext (hrt (.anyTime f)))),hrt⟩

end Ockhamist.Canonical

