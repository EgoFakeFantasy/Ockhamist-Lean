import Ockhamist.Current

namespace Ockhamist.Construction
open Canonical Temporal Address
universe u v
variable {M : Model.{u}}

/-- In the actual address tree the terminal component is future-closed.
Every later point lies at the very same final address. -/
def terminalCopy {R : Address.Rules.{v}} {B : Address.Blocks R} (t : Terminal B)
    (o : (a : Addr R) → (B.frame a).Moment → M.tree.Moment) :
    FinalCopy t.hist (trace t) (o t.address) (fun | .pt a x => o a x) where
  put x := ⟨.pt t.address x.val,.final x.property⟩
  here _ := rfl
  forward _ _ xy := .loc xy
  reflects := by
    rintro x ⟨p,hp⟩ xz
    cases hp with
    | final hy =>
      cases xz with
      | loc xy => exact ⟨⟨_,hy⟩,xy,rfl⟩
      | hop n _ => exact (n.proper rfl).elim
    | prior n hy =>
      have back := rel_prefix xz
      exact (n.proper (n.prefix.antisymm back)).elim

variable (sat : DomainSaturated M) (lc : ∀ p : Occ M,∀ c : Cycle,Holds M c.schema p) (N : CyclicNode M)
noncomputable abbrev outer := blockSystem (sourceMacro sat lc) sat N
noncomputable abbrev cell (a : Addr (rules (sourceMacro sat lc) N)) := starter sat lc (receive N a.val)
noncomputable def physical : (outer sat lc N).tree.Moment → M.tree.Moment
  | .pt a x => (cell sat lc N a).Origin x

theorem local_free_iff (a : Addr (rules (sourceMacro sat lc) N)) (b : ((outer sat lc N).frame a).Hist) :
    (∀ev h,(outer sat lc N).exit a ev h ≠ b) ↔ ¬ (cell sat lc N a).Exit b := by
  constructor
  · intro free bad
    let ev : Event (sourceMacro sat lc) := ⟨receive N a.val,b,bad⟩
    exact free ev rfl rfl
  · intro ok ev leg eq
    obtain ⟨src,path,bad⟩ := ev
    change src=receive N a.val at leg
    subst src; cases eq; exact ok bad

/-- Global C witness existence, before selecting all global temporal
labels: each original occurrence over the given actual address point is
realized on a TERMINATING, hence actual maximal history. The conclusion is
robust for any future-exact global track assigned to that single history. -/
theorem address_current_onto (p : (outer sat lc N).tree.Moment) (q : Occ M) (qx : q.x=physical sat lc N p) :
    ∃ H : (outer sat lc N).tree.Hist, ∃hx : H.val p,
      ∀i lo (t : Track H (physical sat lc N) i lo (fun _=>True)), SameType (t.lab ⟨p,hx⟩) q := by
  cases p with
  | pt a x =>
    let e := cell sat lc N a
    obtain ⟨b,accepted,hb,yes⟩ := e.current_onto x q qx
    let t : Terminal (outer sat lc N) := ⟨a,b,(local_free_iff sat lc N a b).2 accepted⟩
    let C := terminalCopy t (fun a => (cell sat lc N a).Origin)
    let w : Line b := ⟨x,hb⟩
    obtain ⟨j,⟨tr⟩⟩ := e.accepted_local b accepted
    refine ⟨trace t,.final hb,?_⟩
    intro i lo whole
    exact typetrans (type_sym (suffix_unique sat C tr whole w)) (yes _ _ tr)

end Ockhamist.Construction

