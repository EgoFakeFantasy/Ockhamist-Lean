import Ockhamist.Macro

namespace Ockhamist.Canonical
open Construction
universe u
variable {M : Model.{u}}

theorem node_time {x y : M.tree.Moment} (xy : M.tree.lt x y) :
    Before (M:=M) x y := by
  obtain ⟨b,ok,yb⟩ := M.covering y
  exact ⟨⟨x,b,ok,ancestor_mem b xy yb⟩,⟨y,b,ok,yb⟩,ColourEq.refl _,⟨rfl,xy⟩,ColourEq.refl _⟩

theorem time_sub (sat : DomainSaturated M) {x y : M.tree.Moment} (xy : M.tree.lt x y) :
    Sub (node (M:=M) x) (node y) := (sub_iff sat).2 (Or.inr (node_time xy))

/-- An omitted actual history has no greatest actual moment: otherwise the
covering designated history at that moment contains the whole chain. -/
theorem omitted_advances (h : M.tree.Hist) (bad : ¬ M.allowed h) (x : M.tree.Moment) (hx : h.val x) :
    ∃ y, h.val y ∧ M.tree.lt x y := by
  classical
  apply Classical.byContradiction; intro none
  obtain ⟨k,ok,kx⟩ := M.covering x
  apply bad
  have eq : h = k := Attachment.hist_eq_of_sub (fun y hy => by
    rcases h.property.1 hy hx with rfl|yx|xy
    · exact kx
    · exact ancestor_mem k yx kx
    · exact (none ⟨y,hy,xy⟩).elim)
  exact eq ▸ ok

def Achieved (h : M.tree.Hist) (N : Node M) := ∃ x : M.tree.Moment, h.val x ∧ node x = N

theorem history_downward (sat : DomainSaturated M) {h : M.tree.Hist} {x : M.tree.Moment} (hx : h.val x)
    {N : Node M} (le : Sub N (node x)) : Achieved h N := by
  let p := representative N
  have np : node p.x = N := representative_node N
  obtain ⟨k,ok,kx⟩ := M.covering x
  let t : Occ M := ⟨x,k,ok,kx⟩
  rcases (sub_iff sat).1 (np ▸ le) with eqc | strict
  · exact ⟨x,hx,(node_colour sat eqc).symm.trans np⟩
  · obtain ⟨a,ax,colour⟩ := before_ancestor sat t p.x strict
    exact ⟨a.x,ancestor_mem h ax.2 hx,(node_colour sat colour).symm.trans np⟩

/-- The predecessors of any realized condensation node are linearly ordered.
The old actual history witnessing them need not be designated. -/
theorem past_node_linear (sat : DomainSaturated M) {A B D : Node M}
    (ad : Sub A D) (bd : Sub B D) : Sub A B ∨ Sub B A := by
  let p := representative D
  have np : node p.x = D := representative_node D
  obtain ⟨x,hx,nx⟩ := history_downward sat p.through (np ▸ ad)
  obtain ⟨y,hy,ny⟩ := history_downward sat p.through (np ▸ bd)
  rw [←nx,←ny]
  rcases p.h.property.1 hx hy with rfl|xy|yx
  · exact .inl (le_refl _)
  · exact .inl (time_sub sat xy)
  · exact .inr (time_sub sat yx)

def HistUpper (h : M.tree.Hist) (N : Node M) := ∀ x, h.val x → Sub (node x) N

def HistLub (h : M.tree.Hist) (N : Node M) :=
  HistUpper h N ∧ ∀ D, HistUpper h D → Sub N D

theorem omitted_receiver (sat : DomainSaturated M) (h : M.tree.Hist) (bad : ¬ M.allowed h)
    (ne : ∃ x, h.val x) :
    ∃ d : Occ M, Before d.x d.x ∧ HistLub h (node d.x) ∧
      ∀ N, Strict N (node d.x) → Achieved h N := by
  classical
  let I := {x : M.tree.Moment // h.val x}
  let s : I → Occ M := fun i => representative (node (M:=M) i.val)
  have ns (i : I) : node (s i).x = node (M:=M) i.val := representative_node _
  let largest := fun i : I => HistUpper h (node i.val)
  have existsLub : ∃ d : Occ M, Before d.x d.x ∧ HistLub h (node d.x) := by
    by_cases ex : ∃ i, largest i
    · obtain ⟨i,up⟩ := ex
      obtain ⟨y,hy,iy⟩ := omitted_advances h bad i.val i.property
      have cyc := before_pre sat (node_time iy) ((sub_iff sat).1 (up y hy))
      obtain ⟨b,ok,bi⟩ := M.covering i.val
      exact ⟨⟨i.val,b,ok,bi⟩,cyc,up,fun n ub => ub _ i.property⟩
    · have advance (i : I) : ∃ j, Strict (node (s i).x) (node (s j).x) := by
        have notup : ¬ HistUpper h (node i.val) := fun upper => ex ⟨i,upper⟩
        obtain ⟨y,ny⟩ := Classical.not_forall.mp notup
        have hy : h.val y := Classical.byContradiction (fun no => ny (fun h => (no h).elim))
        have no : ¬ Sub (node y) (node i.val) := fun le => ny (fun _ => le)
        have iy : M.tree.lt i.val y := by
          rcases h.property.1 i.property hy with eq|xy|yx
          · exact (no (eq ▸ le_refl _)).elim
          · exact xy
          · exact (no (time_sub sat yx)).elim
        refine ⟨⟨y,hy⟩,?_⟩; rw [ns,ns]; exact ⟨time_sub sat iy,no⟩
      have directed : Directed s := by
        obtain ⟨x,hx⟩ := ne
        refine ⟨⟨⟨x,hx⟩⟩,fun i j => ?_⟩
        rcases h.property.1 i.property j.property with eq|ij|ji
        · exact ⟨i,le_refl _,by change Sub (node (s j).x) (node (s i).x); rw [ns,ns,eq]; exact le_refl _⟩
        · exact ⟨j,by change Sub (node (s i).x) (node (s j).x); rw [ns,ns]; exact time_sub sat ij,le_refl _⟩
        · exact ⟨i,le_refl _,by change Sub (node (s j).x) (node (s i).x); rw [ns,ns]; exact time_sub sat ji⟩
      obtain ⟨d,cy,ub,lub⟩ := cyclic_lub sat s directed advance
      exact ⟨d,cy,fun x hx => ns ⟨x,hx⟩ ▸ ub ⟨x,hx⟩,
        fun N upper => lub N (fun i => ns i ▸ upper _ i.property)⟩
  obtain ⟨d,cy,up,least⟩ := existsLub
  refine ⟨d,cy,⟨up,least⟩,fun N strict => ?_⟩
  apply Classical.byContradiction; intro missing
  apply strict.2
  apply least N
  intro x hx
  exact (past_node_linear sat (up x hx) strict.1).resolve_right (fun le => missing (history_downward sat hx le))

end Ockhamist.Canonical

