import Ockhamist.Attachment

namespace Ockhamist.Attachment
universe u
variable {S : System}

private theorem max_from_cmp {T : Tree} {h : T.Moment → Prop} (ch : T.Chain h)
    (all : ∀ x, (∀y, h y → x=y ∨ T.lt x y ∨ T.lt y x) → h x) : T.MaxChain h :=
  ⟨ch,fun k ck sub x yes => all x (fun y hy => ck yes (sub y hy))⟩

theorem hist_nonempty {T : Tree} (hn : Nonempty T.Moment) (h : T.Hist) : ∃ x, h.val x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨x⟩ := hn
  exact no ⟨x,FO.maximal_comparable h x (fun y hy => (no ⟨y,hy⟩).elim)⟩

theorem hist_eq_of_sub {T : Tree} {a b : T.Hist} (sub : ∀ x, a.val x → b.val x) : a = b :=
  Subtype.ext (funext (fun x => propext ⟨sub x,a.property.2 _ b.property.1 sub x⟩))

inductive Label (S : System) where
  | stay (h : S.base.Hist) (free : ∀ i, S.branch i ≠ h)
  | pass (i : S.I) (h : (S.fiber i).Hist)

def Label.support : Label S → Point S → Prop
  | .stay h _, .old x => h.val x
  | .stay _ _, .kid _ _ => False
  | .pass i _, .old x => (S.branch i).val x
  | .pass i h, .kid j y => ∃ x, h.val x ∧ Point.kid (S:=S) i x = .kid j y

private theorem pass_here {i : S.I} {h : (S.fiber i).Hist} {y : (S.fiber i).Moment} :
    (Label.pass i h).support (.kid i y) ↔ h.val y := by
  constructor
  · rintro ⟨x,hx,e⟩; cases e; exact hx
  · exact fun hy => ⟨y,hy,rfl⟩

theorem label_max (c : Label S) : S.tree.MaxChain c.support := by
  cases c with
  | stay h free =>
    apply max_from_cmp
    · intro p q hp hq
      cases p <;> cases q
      · exact old_cmp.2 (h.property.1 hp hq)
      all_goals contradiction
    · intro p comp
      cases p with
      | old x => exact FO.maximal_comparable h x (fun y hy => old_cmp.1 (comp (.old y) hy))
      | kid i z =>
        apply False.elim
        apply free i
        exact (hist_eq_of_sub (a:=h) (b:=S.branch i) (fun x hx => before_kid.1 (cmp_swap (comp (.old x) hx)))).symm
  | pass i h =>
    obtain ⟨w,hw⟩ := hist_nonempty (S.inhabited i) h
    apply max_from_cmp
    · intro p q hp hq
      cases p with
      | old x => cases q with
        | old y => exact old_cmp.2 ((S.branch i).property.1 hp hq)
        | kid j y => obtain ⟨z,_,e⟩ := hq; cases e; exact before_kid.2 hp
      | kid j y => obtain ⟨z,hz,e⟩ := hp; cases e
                   cases q with
                   | old t => exact cmp_swap (before_kid.2 hq)
                   | kid k v => obtain ⟨r,hr,e⟩ := hq; cases e; exact kid_cmp.2 (h.property.1 hz hr)
    · intro p comp
      have seen := comp (.kid i w) (pass_here.2 hw)
      cases p with
      | old x => exact before_kid.1 seen
      | kid j z =>
        have e := same_key seen
        cases e
        apply pass_here.2
        apply FO.maximal_comparable h z
        exact fun y hy => kid_cmp.1 (comp (.kid _ y) (pass_here.2 hy))

def realized (l : Label S) : S.tree.Hist := ⟨l.support,label_max l⟩

/-- A maximal chain in the glued tree which visits a fiber contains exactly
the entire old recipient branch, never merely a cofinal tail of it. -/
theorem lock_base (h : S.tree.Hist) {i : S.I} {z : (S.fiber i).Moment}
    (inside : h.val (.kid i z)) (x : S.base.Moment) : h.val (.old x) ↔ (S.branch i).val x :=
  ⟨fun hx => before_kid.1 (h.property.1 hx inside),fun hx =>
    ancestor_mem h (Edge.enter hx : Edge S (.old x) (.kid i z)) inside⟩

/-- Exhaustive classification of ALL actual maximal chains, not just ones
in a designated covering collection. -/
theorem onto_actual (h : S.tree.Hist) : ∃ c : Label S, realized c = h := by
  classical
  by_cases visits : ∃ i z, h.val (.kid i z)
  · obtain ⟨i,z,hz⟩ := visits
    have locked {j v} (h' : h.val (.kid j v)) : j = i := same_key (h.property.1 h' hz)
    let k : (S.fiber i).Hist := ⟨fun y => h.val (.kid i y), max_from_cmp
      (fun {x y} hx hy => kid_cmp.1 (h.property.1 hx hy)) (by
      intro x all
      apply FO.maximal_comparable h (.kid i x)
      intro p hp
      cases p with
      | old y => exact cmp_swap (before_kid.2 ((lock_base h hz y).1 hp))
      | kid j y => have e := locked hp; cases e; exact kid_cmp.2 (all y hp))⟩
    refine ⟨.pass i k,Subtype.ext (funext (fun p => propext ?_))⟩
    cases p with
    | old y => exact (lock_base h hz y).symm
    | kid j y =>
      constructor
      · rintro ⟨v,hv,e⟩; cases e; exact hv
      · intro hp; have e := locked hp; cases e; exact ⟨y,hp,rfl⟩
  · have absent (i) (y : (S.fiber i).Moment) : ¬ h.val (.kid i y) := fun hp => visits ⟨i,y,hp⟩
    let k : S.base.Hist := ⟨fun x => h.val (.old x),max_from_cmp
      (fun {x y} hx hy => old_cmp.1 (h.property.1 hx hy)) (by
        intro x all
        apply FO.maximal_comparable h (.old x)
        intro p hp
        cases p with
        | old y => exact old_cmp.2 (all y hp)
        | kid j y => exact (absent j y hp).elim)⟩
    have free (i) : S.branch i ≠ k := by
      intro eq
      obtain ⟨z⟩ := S.inhabited i
      apply absent i z
      apply FO.maximal_comparable h (.kid i z)
      intro p hp
      cases p with
      | old y => exact cmp_swap (before_kid.2 (show (S.branch i).val y from eq ▸ hp))
      | kid j y => exact (absent j y hp).elim
    refine ⟨.stay k free,Subtype.ext (funext (fun p => propext ?_))⟩
    cases p with
    | old y => exact Iff.rfl
    | kid i y => exact ⟨False.elim,fun hp => absent i y hp⟩

end Ockhamist.Attachment

