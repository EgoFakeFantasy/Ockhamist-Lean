import Ockhamist.MacroExact

namespace Ockhamist.Construction
open Canonical Foundation Address
universe u v
variable {M : Model.{u}} {W : Macro.{u,v} M}

theorem greatest_unique {C : Event W → Prop} (lin : LinearOn StepLt C) {x y}
    (a : Greatest C x) (b : Greatest C y) : x=y := by
  rcases lin x y a.1 b.1 with eq|xy|yx
  · exact eq
  · exact (xy.2 (a.2 _ b.1)).elim
  · exact (yx.2 (b.2 _ a.1)).elim

theorem recv_greatest (root : CyclicNode M) {C : Event W → Prop} (lin : LinearOn StepLt C)
    (e : Event W) (ge : Greatest C e) : receive root C=e.receiver := by
  classical
  have ex : ∃x,Greatest C x := ⟨e,ge⟩
  have ne : ∃x,C x := ⟨e,ge.1⟩
  have choose := greatest_unique lin ex.choose_spec ge
  simp [receive,ne,ex,choose]

theorem receiver_under (sat : DomainSaturated M) (root : CyclicNode M) {C : Event W → Prop}
    (line : LinearOn StepLt C) {N : Node M} (rootLe : Sub root.val N)
    (bounded : ∀ e, C e → Sub e.receiver.val N) : Sub (receive root C).val N := by
  classical
  by_cases ne : ∃e,C e
  · by_cases ex : ∃e,Greatest C e
    · obtain ⟨e,ge⟩ := ex
      rw [recv_greatest root line e ge]; exact bounded e ge.1
    · exact (limit_contract sat root line ne ex).2 N (fun e ce => le_trans (W.progress _ _ _).1 (bounded e ce))
  · simpa [receive,ne] using rootLe

theorem after_event (sat : DomainSaturated M) (root : CyclicNode M) {C : Addr (rules W root)}
    {e} (ce : C.val e) : Sub (Event.receiver e).val (receive root C.val).val := by
  classical
  by_cases ge : Greatest C.val e
  · rw [recv_greatest root C.property.lin e ge]; exact le_refl _
  · have gt : ∃ x, C.val x ∧ StepLt e x := Classical.byContradiction (fun none => ge ⟨ce,fun x cx =>
      (C.property.lin e x ce cx).elim (fun eq => eq ▸ le_refl _)
        (fun h => h.elim (fun ex => (none ⟨x,cx,ex⟩).elim) (fun xe => xe.1))⟩)
    obtain ⟨j,⟨cj,ej⟩,minimal⟩ := C.property.min (fun x => C.val x ∧ StepLt e x) (fun _ h => h.1) gt
    have top : Greatest (cut C j).val e := by
      refine ⟨⟨ce,ej⟩,fun x hx => ?_⟩
      rcases C.property.lin x e hx.1 ce with eq|xe|ex
      · exact eq ▸ le_refl _
      · exact xe.1
      · exact (minimal x ⟨hx.1,ex⟩ hx.2).elim
    have en : receive root (cut C j).val=e.receiver := recv_greatest root (cut C j).property.lin _ top
    have je : j.src=receive root (cut C j).val := C.property.ok j cj
    rw [← en,← je]; exact (above_all sat root C.property.lin j cj).1

/-- SP287.3. Every intermediate node belongs to one actual exit's half-open
rank interval; in particular countable LIMIT unions leave no uncovered node.
Only valid event marks and actual least limit reception are used. -/
theorem no_skipped_interval (sat : DomainSaturated M) (root : CyclicNode M) (C : Addr (rules W root))
    (N : Node M) (rootLe : Sub root.val N) (below : Strict N (receive root C.val).val) :
    ∃ e : Event W, C.val e ∧ Sub e.rank N ∧ Strict N e.receiver.val := by
  classical
  have ex : ∃e, C.val e ∧ ¬ Sub e.receiver.val N := by
    apply Classical.byContradiction
    intro no; apply below.2
    exact receiver_under sat root C.property.lin rootLe (fun e ce => Classical.byContradiction (fun hi => no ⟨e,ce,hi⟩))
  obtain ⟨e,⟨ce,above⟩,first⟩ := C.property.min (fun e => C.val e ∧ ¬ Sub e.receiver.val N)
    (fun _ h => h.1) ex
  have entry : e.src=receive root (cut C e).val := C.property.ok _ ce
  have old : ∀ x, (cut C e).val x → Sub x.receiver.val N := fun x hx =>
    Classical.byContradiction (fun n => first x ⟨hx.1,n⟩ hx.2)
  have lo : Sub e.rank N := by change Sub e.src.val N; rw [entry]; exact receiver_under sat root (cut C e).property.lin rootLe old
  have comp := past_node_linear sat below.1 (after_event sat root ce)
  exact ⟨e,ce,lo,comp.resolve_right above,above⟩

end Ockhamist.Construction

