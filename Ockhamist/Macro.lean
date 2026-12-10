import Ockhamist.LimitNodes

namespace Ockhamist.Construction
open Canonical Foundation
universe u v
variable {M : Model.{u}}

abbrev CyclicNode (M : Model) := {n : Node M // ∃ p : Occ M, node p.x=n ∧ Before p.x p.x}

/-- Data of local open macroblocks; no hypotheses of a completed global
tree, of a saturated extension, or of a designated full family. -/
structure Macro (M : Model.{u}) where
  frame : CyclicNode M → Tree.{v}
  nonempty : ∀ a, Nonempty (frame a).Moment
  exit : ∀ a, (frame a).Hist → Prop
  dest : ∀ a b, exit a b → CyclicNode M
  progress : ∀ a b ex, Strict a.val (dest a b ex).val

structure Event (W : Macro.{u,v} M) where
  src : CyclicNode M
  path : (W.frame src).Hist
  exits : W.exit src path

variable {W : Macro.{u,v} M}

abbrev Event.rank (e : Event W) : Node M := e.src.val
def Event.receiver (e : Event W) : CyclicNode M := W.dest e.src e.path e.exits

def le_refl (a : Node M) : Sub a a := fun _ h => h
def le_trans {a b c : Node M} (h : Sub a b) (k : Sub b c) : Sub a c := fun x hx => k x (h x hx)
theorem lt_le {a b c : Node M} (h : Strict a b) (k : Sub b c) : Strict a c :=
  ⟨le_trans h.1 k,fun r => h.2 (le_trans k r)⟩
theorem le_lt {a b c : Node M} (h : Sub a b) (k : Strict b c) : Strict a c :=
  ⟨le_trans h k.1,fun r => k.2 (le_trans r h)⟩

def StepLt (e f : Event W) := Strict e.rank f.rank

def Greatest (C : Event W → Prop) (e : Event W) :=
  C e ∧ ∀ f, C f → Sub f.rank e.rank

def CLub (C : Event W → Prop) (D : CyclicNode M) :=
  (∀ e, C e → Sub e.rank D.val) ∧ ∀ N : Node M, (∀ e, C e → Sub e.rank N) → Sub D.val N

theorem advance {C : Event W → Prop} (line : LinearOn StepLt C)
    (nomax : ¬∃e, Greatest C e) (e) (ce : C e) : ∃ f, C f ∧ StepLt e f := by
  classical
  apply Classical.byContradiction
  intro no
  apply nomax; refine ⟨e,ce,fun f cf => ?_⟩
  rcases line e f ce cf with rfl|ef|fe
  · exact le_refl _
  · exact (no ⟨f,cf,ef⟩).elim
  · exact fe.1

theorem cl_exists (sat : DomainSaturated M) {C : Event W → Prop}
    (line : LinearOn StepLt C) (nonempty : ∃e,C e) (nomax : ¬∃e, Greatest C e) :
    ∃ D : CyclicNode M, CLub C D := by
  let I := {e : Event W // C e}
  let s : I → Occ M := fun e => representative e.val.rank
  have nodes (i : I) : node (s i).x = i.val.rank := representative_node _
  have d : Directed s := by
    obtain ⟨e,ce⟩ := nonempty
    refine ⟨⟨⟨e,ce⟩⟩,fun i j => ?_⟩
    rcases line i.val j.val i.property j.property with eq|lt|gt
    · exact ⟨i,le_refl _,by change Sub (node (s j).x) (node (s i).x); rw [nodes,nodes,eq]; exact le_refl _⟩
    · exact ⟨j,by change Sub (node (s i).x) (node (s j).x); rw [nodes,nodes]; exact lt.1,le_refl _⟩
    · exact ⟨i,le_refl _,by change Sub (node (s j).x) (node (s i).x); rw [nodes,nodes]; exact gt.1⟩
  have move (i : I) : ∃ j, Strict (node (s i).x) (node (s j).x) := by
    obtain ⟨e,ce,ef⟩ := advance line nomax _ i.property
    refine ⟨⟨e,ce⟩,?_⟩; rw [nodes,nodes]; exact ef
  obtain ⟨t,cy,up,min⟩ := cyclic_lub sat s d move
  exact ⟨⟨node t.x,t,rfl,cy⟩,fun e ce => nodes ⟨e,ce⟩ ▸ up ⟨e,ce⟩,
    fun N ub => min N (fun i => nodes i ▸ ub i.val i.property)⟩

/-- Empty address uses the requested root, successor uses the exact chosen
exit receiver, limit uses the proved least cyclic upper node. The fallback
only operates on malformed raw predicates, never a valid nonempty limit. -/
noncomputable def receive (root : CyclicNode M) (C : Event W → Prop) : CyclicNode M := by
  classical
  exact if _ : ∃e,C e then
    if h : ∃e, Greatest C e then h.choose.receiver
    else if h : ∃D, CLub C D then h.choose else root
  else root

theorem receive_root (root : CyclicNode M) :
    receive (W:=W) root (fun _ => False) = root := by simp [receive]

theorem limit_contract (sat : DomainSaturated M) (root : CyclicNode M) {C : Event W → Prop}
    (lin : LinearOn StepLt C) (ne : ∃e,C e) (no : ¬∃e,Greatest C e) :
    CLub C (receive root C) := by
  classical
  have ex := cl_exists sat lin ne no
  simpa [receive,ne,no,ex] using ex.choose_spec

theorem above_all (sat : DomainSaturated M) (root : CyclicNode M) {C : Event W → Prop}
    (line : LinearOn StepLt C) (e) (ce : C e) : Strict e.rank (receive root C).val := by
  classical
  have ne : ∃e,C e := ⟨_,ce⟩
  by_cases ex : ∃e, Greatest C e
  · have eq : receive root C = ex.choose.receiver := by simp [receive,ne,ex]
    rw [eq]
    exact le_lt (ex.choose_spec.2 e ce) (W.progress _ _ _)
  · obtain ⟨f,cf,ef⟩ := advance line ex e ce
    exact lt_le ef ((limit_contract sat root line ne ex).1 f cf)

noncomputable def rules (W : Macro.{u,v} M) (root : CyclicNode M) : Address.Rules where
  E := Event W
  lt := StepLt
  ir e h := h.2 (le_refl _)
  tr := fun a b => lt_le a b.1
  legal C e := e.src = receive root C

/-- The private library now supplies every limit-reception requirement of the
address tree from actual source saturation and local strictly advancing exits.
The rank is a real condensation SCC (an element of CyclicNode). -/
noncomputable def blockSystem (W : Macro.{u,u} M) (sat : DomainSaturated M) (root : CyclicNode M) :
    Address.Blocks (rules W root) where
  frame a := W.frame (receive root a.val)
  inhabited a := W.nonempty _
  exit a e ok := (show e.src = receive root a.val from ok) ▸ e.path
  higher a e ok f cf := by
    change Strict f.rank e.src.val
    rw [show e.src = receive root a.val from ok]
    exact above_all sat root a.property.lin f cf

theorem macro_exhausts (W : Macro.{u,u} M) (sat : DomainSaturated M) (root : CyclicNode M)
    (h : (blockSystem W sat root).tree.Hist) :
    ∃ t : Address.Terminal (blockSystem W sat root), Address.trace t = h :=
  Address.all_actual h

end Ockhamist.Construction

