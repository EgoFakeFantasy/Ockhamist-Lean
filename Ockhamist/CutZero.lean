import Ockhamist.CutReceiver

namespace Ockhamist.Construction
open Canonical Temporal
universe u
variable {M : Model.{u}}

def ZeroAt (E : Node M) (i : TimeIndex M) := ∀ p q : Occ M,
  idx p=i → idx q=i → node p.x=E → node q.x=E → Flow p q

theorem zero_from_original (sat : DomainSaturated M) (E : CyclicNode M)
    (valid : ∀ p : Occ M, ∀ c : Cycle, Holds M c.schema p) :
    ∃ w : Occ M, node w.x=E.val ∧ ZeroAt E.val (idx w) := by
  obtain ⟨d,ed,cy⟩ := E.property
  obtain ⟨z,ez,zz⟩ := original_finite_LC_gives_actual_zero sat d cy (valid d)
  refine ⟨z,ez.trans ed,fun p q pi qi pn qn => ?_⟩
  obtain ⟨r,pr,rq⟩ := zz p q pi qi (pn.trans ed.symm) (qn.trans ed.symm)
  exact flow_of_same (type_refl p) rq (real_flow pr)

theorem time_if_strict (sat : DomainSaturated M) {h : M.tree.Hist} {x y}
    (hx : h.val x) (hy : h.val y) (strict : Strict (node x) (node y)) : M.tree.lt x y := by
  rcases h.property.1 hx hy with rfl|xy|yx
  · exact (strict.2 strict.1).elim
  · exact xy
  · exact (strict.2 (time_sub sat yx)).elim

/-- A history meeting a genuinely later point of the chosen zero-witness
history shares its physical E-segment (not necessarily its types). The
strictly cofinal colour witnesses transfer to the new component; the
settled/future separation lemma converts them to all exact future TYPES. -/
theorem zero_of_shared_above (sat : DomainSaturated M) (u g : Occ M)
    (zero : ZeroAt (node u.x) (idx u)) (a : M.tree.Moment) (ua : u.h.val a) (ga : g.h.val a)
    (higher : Strict (node u.x) (node a)) : ZeroAt (node u.x) (idx g) := by
  let E := node u.x
  let S := spectrum sat
  have colours (p q : Occ M) (hp : AtNode S E (comp g.h) p) (hq : AtNode S E (comp g.h) q) :
      ∃ v, p.later v ∧ AtNode S E (comp g.h) v ∧ SameColour v q := by
    have pi := (comp_eq_idx p g).1 hp.2
    obtain ⟨r,gr,rp⟩ := idx_image sat pi (show p.h=p.h from rfl)
    have rn : node r.x = E := (node_colour sat (type_colour rp)).trans hp.1
    have rg : g.h.val r.x := gr ▸ r.through
    have rx : M.tree.lt r.x a := time_if_strict sat rg ga (rn ▸ higher)
    let r0 : Occ M := ⟨r.x,u.h,u.allowed,ancestor_mem u.h rx ua⟩
    have qEq : node q.x = node u.x := hq.1
    obtain ⟨q0,qx,qi⟩ := component_at sat u q.x (by rw [qEq]; exact le_refl _)
    have qn : node q0.x=E := (congrArg node qx).trans hq.1
    obtain ⟨y,ry,yq⟩ := flow_image sat (zero r0 q0 (idx_history rfl) qi rn qn)
    have yn : node y.x=E := (node_colour sat (type_colour yq)).trans qn
    have yu : u.h.val y.x := ry.1 ▸ y.through
    have yx : M.tree.lt y.x a := time_if_strict sat yu ua (yn ▸ higher)
    let v : Occ M := ⟨y.x,g.h,g.allowed,ancestor_mem g.h yx ga⟩
    have rv : r.later v := ⟨gr.symm,ry.2⟩
    obtain ⟨z,pz,zv⟩ := flow_image sat (flow_of_same rp (type_refl v) (real_flow rv))
    have yc : ColourEq y.x q.x := qx ▸ type_colour yq
    have zc : ColourEq z.x q.x := (type_colour zv).trans yc
    exact ⟨z,pz,⟨(node_colour sat zc).trans hq.1,(comp_eq_idx z g).2 ((idx_history pz.1).symm.trans pi)⟩,
      fun f => (dia_pos z f).trans ((zc f).trans (dia_pos q f).symm)⟩
  intro p q pi qi pn qn
  obtain ⟨z,pz,zq⟩ := absorb_full_colours sat S E (comp g.h) colours p q
    ⟨pn,(comp_eq_idx p g).2 pi⟩ ⟨qn,(comp_eq_idx q g).2 qi⟩
  exact flow_of_same (type_refl p) zq (real_flow pz)

theorem zero_at_cut_param (sat : DomainSaturated M) (u : Occ M)
    (zero : ZeroAt (node u.x) (idx u)) (a : M.tree.Moment) (ua : u.h.val a)
    (later : Strict (node u.x) (node a)) (q : Occ M) (access : Sub (node a) (node q.x)) :
    ZeroAt (node u.x) (idx q) := by
  obtain ⟨g,ga,gq⟩ := component_at sat q a access
  have gh : g.h.val a := ga ▸ g.through
  exact gq ▸ zero_of_shared_above sat u g zero a ua gh later

end Ockhamist.Construction

