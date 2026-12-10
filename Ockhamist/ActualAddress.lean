import Ockhamist.Blocks

namespace Ockhamist.Address
open Foundation
universe u
variable {R : Rules.{u}} {B : Blocks R}

def Visits (h : B.tree.Hist) (a : Addr R) := ∃ x, h.val (.pt a x)

theorem visited_chain (h : B.tree.Hist) (a b : Addr R) (va : Visits h a) (vb : Visits h b) :
    Prefix a b ∨ Prefix b a := by
  obtain ⟨x,hx⟩ := va; obtain ⟨y,hy⟩ := vb
  rcases h.property.1 hx hy with eq|ab|ba
  · cases eq; exact .inl (Prefix.refl _)
  · exact .inl (rel_prefix ab)
  · exact .inr (rel_prefix ba)

def last (h : B.tree.Hist) : Addr R := union (Visits h) (visited_chain h)

theorem below_last (h : B.tree.Hist) {a} (v : Visits h a) : Prefix a (last h) :=
  prefix_union (visited_chain h) v

/-- A genuine maximal history cannot disappear beyond all earlier blocks.
If its union address were not visited, every point of the nonempty limit
block would extend that same actual chain. No ω-chain shortcut or hidden
full-history premise is needed. -/
theorem visits_last (h : B.tree.Hist) : Visits h (last h) := by
  classical
  apply Classical.byContradiction
  intro absent
  obtain ⟨z⟩ := B.inhabited (last h)
  apply absent
  refine ⟨z,FO.maximal_comparable h (.pt (last h) z) ?_⟩
  intro p hp
  cases p with
  | pt a x =>
    have va : Visits h a := ⟨x,hp⟩
    have ne : a ≠ last h := fun eq => absent (eq ▸ va)
    obtain ⟨e,n⟩ := first_new (below_last h va) ne
    obtain ⟨b,vb,eb⟩ := n.mem
    obtain ⟨w,hw⟩ := vb
    have mb := n.middle (below_last h ⟨w,hw⟩) eb
    have on := (restrict_hop mb x w).1 (h.property.1 hp hw)
    exact .inr (.inr (.hop n on))

theorem at_earlier {h : B.tree.Hist} {a e} (n : Next a (last h) e) (x : (B.frame a).Moment) :
    h.val (.pt a x) ↔ (B.exit a e n.legal).val x := by
  obtain ⟨z,hz⟩ := visits_last h
  exact ⟨fun hx => (restrict_hop n x z).1 (h.property.1 hx hz),
    fun hx => ancestor_mem h (Rel.hop (y:=z) n hx) hz⟩

theorem max_from_comp {T : Tree} {g : T.Moment → Prop} (ch : T.Chain g)
    (closed : ∀ x, (∀ y, g y → x=y ∨ T.lt x y ∨ T.lt y x) → g x) : T.MaxChain g :=
  ⟨ch,fun _ ck sub x hx => closed x (fun y hy => ck hx (sub y hy))⟩

def endHist (h : B.tree.Hist) : (B.frame (last h)).Hist := by
  let a := last h
  refine ⟨fun x => h.val (.pt a x),max_from_comp (fun {x y} hx hy => cmp_frame.1 (h.property.1 hx hy)) ?_⟩
  intro x part
  apply FO.maximal_comparable h (.pt a x)
  intro p hp
  cases p with
  | pt b y =>
    classical
    by_cases eq : b=a
    · subst b; exact cmp_frame.2 (part y hp)
    · obtain ⟨e,n⟩ := first_new (below_last h ⟨y,hp⟩) eq
      exact .inr (.inr (.hop n ((at_earlier n y).1 hp)))

theorem end_free (h : B.tree.Hist) (e : R.E) (leg : R.legal (last h).val e) :
    B.exit (last h) e leg ≠ endHist h := by
  classical
  intro eq
  let a := last h
  let next := append a e leg (B.higher a e leg)
  have n : Next a next e := next_append _ _ _ _
  obtain ⟨z⟩ := B.inhabited next
  have hz : h.val (.pt next z) := by
    apply FO.maximal_comparable h (.pt next z)
    intro p hp
    cases p with
    | pt b y =>
      by_cases same : b=a
      · subst b
        have on : (B.exit a e n.legal).val y := eq ▸ hp
        exact .inr (.inr (.hop n on))
      · obtain ⟨g,m⟩ := first_new (below_last h ⟨y,hp⟩) same
        exact .inr (.inr (.hop (m.lift n.prefix) ((at_earlier m y).1 hp)))
  exact n.proper (n.prefix.antisymm (below_last h ⟨z,hz⟩))

structure Terminal (B : Blocks R) where
  address : Addr R
  hist : (B.frame address).Hist
  free : ∀ e leg, B.exit address e leg ≠ hist

inductive InTrace (t : Terminal B) : Pt B → Prop where
  | final {x} : t.hist.val x → InTrace t (.pt t.address x)
  | prior {a e x} (n : Next a t.address e) : (B.exit a e n.legal).val x → InTrace t (.pt a x)

theorem trace_chain (t : Terminal B) : B.tree.Chain (InTrace t) := by
  intro p q hp hq
  cases hp with
  | final h => cases hq with
    | final k => exact cmp_frame.2 (t.hist.property.1 h k)
    | prior n k => exact .inr (.inr (.hop n k))
  | prior a h => cases hq with
    | final _ => exact .inr (.inl (.hop a h))
    | prior b k =>
      rcases compare_previous a b with ⟨ab,ef⟩|n|n
      · cases ab; cases ef; exact cmp_frame.2 ((B.exit _ _ a.legal).property.1 h k)
      · exact .inr (.inl (.hop n h))
      · exact .inr (.inr (.hop n k))

theorem trace_max (t : Terminal B) : B.tree.MaxChain (InTrace t) := by
  apply max_from_comp (trace_chain t)
  intro p comp
  obtain ⟨z,hz⟩ := Attachment.hist_nonempty (B.inhabited _) t.hist
  cases p with
  | pt a x =>
    classical
    by_cases eq : a=t.address
    · subst a; exact .final (FO.maximal_comparable t.hist x (fun y hy => cmp_frame.1 (comp _ (.final hy))))
    have anchor := comp _ (.final hz)
    rcases anchor with q | before | after
    · cases q; exact (eq rfl).elim
    · obtain ⟨e,n⟩ := first_new (rel_prefix before) eq
      exact .prior n ((restrict_hop n x z).1 (Or.inr (Or.inl before)))
    · obtain ⟨e,n⟩ := first_new (rel_prefix after) (Ne.symm eq)
      apply False.elim
      apply t.free e n.legal
      apply Eq.symm
      apply Attachment.hist_eq_of_sub
      intro y hy
      exact (restrict_hop n y x).1 (invert (comp _ (.final hy)))

def trace (t : Terminal B) : B.tree.Hist := ⟨InTrace t,trace_max t⟩

/-- OA287.3, the all-actual-maximal-histories part: terminal labels enumerate
the full history set of the constructed tree. Point-coverage by selected
histories is not used in, and cannot replace, this statement. -/
theorem all_actual (h : B.tree.Hist) : ∃ t : Terminal B, trace t = h := by
  let t : Terminal B := ⟨last h,endHist h,end_free h⟩
  refine ⟨t,Eq.symm (Attachment.hist_eq_of_sub (a:=h) (b:=trace t) ?_)⟩
  intro p hp
  cases p with
  | pt a x =>
    classical
    by_cases eq : a=last h
    · subst a; exact .final hp
    · obtain ⟨e,n⟩ := first_new (below_last h ⟨x,hp⟩) eq
      exact .prior n ((at_earlier n x).1 hp)

end Ockhamist.Address

