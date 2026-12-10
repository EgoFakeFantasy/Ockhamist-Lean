import Ockhamist.AddressC

namespace Ockhamist.Construction
open Canonical Temporal
universe u v
variable {M : Model.{u}} {T : Tree.{v}}

/-- Whole-history certificate of the LOCAL data needed in the global
splicing proof. Its fields make explicit the exact half-open intervals;
the theorem below derives the actual full-history F/P images, not just
global coverage of unordered sets of types. -/
structure Tour (h : T.Hist) (org : T.Moment → M.tree.Moment) (root : Node M) (i : TimeIndex M) where
  J : Type v
  frame : J → Tree.{v}
  line : (j : J) → (frame j).Hist
  physical : (j : J) → (frame j).Moment → M.tree.Moment
  low : J → Node M
  hi : J → Node M → Prop
  track : (j : J) → Track (line j) (physical j) i (Sub (low j)) (hi j)
  place : (j : J) → Line (line j) → Line h
  inject : ∀ j k x y, place j x=place k y → (⟨j,x⟩ : Sigma (fun l=>Line (line l)))=⟨k,y⟩
  onto : ∀ x : Line h,∃p : Sigma (fun l=>Line (line l)), place p.1 p.2=x
  here : ∀ j x, org (place j x).val=physical j x.val
  localOrd : ∀ j x y, T.lt (place j x).val (place j y).val ↔ (frame j).lt x.val y.val
  lt : J → J → Prop
  compare : ∀j k, j=k ∨ lt j k ∨ lt k j
  across : ∀j k, lt j k → ∀x y, T.lt (place j x).val (place k y).val
  root_low : ∀j, Sub root (low j)
  lower_mono : ∀j k, lt j k → Sub (low j) (low k)
  edge : ∀j k, lt j k → ∃d : Occ M, Initial d ∧ idx d=i ∧ Sub (node d.x) (low k) ∧
    (∀n, hi j n ↔ Strict n (node d.x)) ∧ EndProfile (track j) d
  windows : ∀q : Occ M,idx q=i → Sub root (node q.x) → ∃j, Sub (low j) (node q.x) ∧ hi j (node q.x)

namespace Tour
variable {h : T.Hist} {org : T.Moment → M.tree.Moment} {root : Node M} {i : TimeIndex M}
    (S : Tour h org root i)

noncomputable def atp (x : Line h) := (S.onto x).choose
theorem atp_eq (x : Line h) : S.place (S.atp x).1 (S.atp x).2=x := (S.onto x).choose_spec
theorem atp_place (j : S.J) (v : Line (S.line j)) : S.atp (S.place j v)=⟨j,v⟩ :=
  S.inject _ _ _ _ (S.atp_eq _)

noncomputable def read (x : Line h) := (S.track (S.atp x).1).lab (S.atp x).2
theorem on (j) (x : Line (S.line j)) : S.read (S.place j x)=(S.track j).lab x := by
  unfold read; rw [S.atp_place]

theorem flow_across (sat : DomainSaturated M) (j k) (jk : S.lt j k) (x : Line (S.line j))
    (y : Line (S.line k)) : Flow ((S.track j).lab x) ((S.track k).lab y) := by
  classical
  obtain ⟨d,ini,di,dk,_,endp⟩ := S.edge j k jk
  obtain ⟨xd,cap⟩ := endp x
  have dy := le_trans dk ((S.track k).lower y)
  by_cases eq : node ((S.track j).lab x).x=node d.x
  · exact flow_trans (cap eq).2 ((ini.all_future _).2 ⟨di.trans ((S.track k).index y).symm,dy⟩)
  · have strict : Strict (node ((S.track j).lab x).x) (node d.x) :=
      ⟨xd,fun rev => eq ((node_iff sat).2 ⟨(sub_iff sat).1 xd,(sub_iff sat).1 rev⟩)⟩
    exact flow_strict sat (((S.track j).index x).trans ((S.track k).index y).symm) (lt_le strict dy)

noncomputable def assemble (sat : DomainSaturated M) : Track h org i (Sub root) (fun _=>True) := by
  classical
  refine ⟨S.read,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z; obtain ⟨⟨j,x⟩,rfl⟩ := S.onto z
    exact S.on j x ▸ ((S.track j).here x).trans (S.here j x).symm
  · intro z; obtain ⟨⟨j,x⟩,rfl⟩ := S.onto z
    exact S.on j x ▸ (S.track j).index x
  · intro z; obtain ⟨⟨j,x⟩,rfl⟩ := S.onto z
    exact S.on j x ▸ le_trans (S.root_low j) ((S.track j).lower x)
  · intro a b ab
    obtain ⟨⟨j,x⟩,rfl⟩ := S.onto a; obtain ⟨⟨k,y⟩,rfl⟩ := S.onto b
    rw [S.on,S.on]
    rcases S.compare j k with rfl|jk|kj
    · exact (S.track _).forward x y ((S.localOrd _ _ _).1 ab)
    · exact S.flow_across sat _ _ jk _ _
    · exact (T.irrefl _ (T.trans ab (S.across _ _ kj y x))).elim
  · intro z q flow inRoot
    obtain ⟨⟨j,x⟩,rfl⟩ := S.onto z; rw [S.on] at flow
    by_cases own : Sub (S.low j) (node q.x)
    · obtain ⟨y,yx,eq⟩ := (S.track j).past x q flow own
      exact ⟨S.place j y,(S.localOrd _ _ _).2 yx,S.on j y ▸ eq⟩
    · have qi := (flow_rank sat flow).1.trans ((S.track j).index x)
      obtain ⟨k,kq,high⟩ := S.windows q qi inRoot
      obtain ⟨y,eq⟩ := (S.track k).covers q qi kq high
      have earlier : S.lt k j := by
        rcases S.compare j k with rfl|jk|kj
        · exact (own kq).elim
        · exact (own (le_trans (S.lower_mono _ _ jk) kq)).elim
        · exact kj
      exact ⟨S.place k y,S.across _ _ earlier y x,S.on k y ▸ eq⟩
  · intro z q flow _
    obtain ⟨⟨j,x⟩,rfl⟩ := S.onto z; rw [S.on] at flow
    by_cases own : S.hi j (node q.x)
    · obtain ⟨y,xy,eq⟩ := (S.track j).future x q flow own
      exact ⟨S.place j y,(S.localOrd _ _ _).2 xy,S.on j y ▸ eq⟩
    · have qi := (flow_rank sat flow).1.symm.trans ((S.track j).index x)
      have low := le_trans ((S.track j).lower x) (flow_rank sat flow).2
      obtain ⟨k,kq,hi⟩ := S.windows q qi (le_trans (S.root_low j) low)
      obtain ⟨y,eq⟩ := (S.track k).covers q qi kq hi
      have later : S.lt j k := by
        rcases S.compare j k with rfl|jk|kj
        · exact (own hi).elim
        · exact jk
        · obtain ⟨d,_,_,dj,hd,_⟩ := S.edge k j kj
          exact (((hd _).1 hi).2 (le_trans dj low)).elim
      exact ⟨S.place k y,S.across _ _ later x y,S.on k y ▸ eq⟩
  · intro q qi low _
    obtain ⟨j,jq,hi⟩ := S.windows q qi low
    obtain ⟨x,eq⟩ := (S.track j).covers _ qi jq hi
    exact ⟨S.place j x,S.on j x ▸ eq⟩

end Tour
end Ockhamist.Construction

