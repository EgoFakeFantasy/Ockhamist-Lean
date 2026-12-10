import Ockhamist.Entry

namespace Ockhamist.Construction
open Canonical Temporal Cut Restart
universe u
variable {M : Model.{u}}

namespace Entry
variable (e : Entry M)

def LeafLub (A : Anchors M.tree) (b : A.frame.Hist) (D : Node M) :=
  CutUpper A b D ∧ ∀ N, CutUpper A b N → Sub D N

/-- A RECEIPT records the precise terminal omitted history which determined
the boundary, AND that the chosen destination is its least upper node. It is
not sufficient to pick an arbitrary cyclic node higher than E. -/
def Receipt (H : e.layer.tree.Hist) (D : Node M) :=
  (∃ (h : e.restart.tree.Hist) (free : ∀j,e.layer.branch j ≠ h) (b : e.core.frame.Hist),
    Attachment.realized (.stay (S:=e.layer) h free)=H ∧ e.Finish h b ∧
    ¬ M.allowed (e.core.liftHist b) ∧ LeafLub e.core b D)
  ∨ (∃ (j : e.layer.I) (b : (e.after j).frame.Hist),
    Attachment.realized (.pass (S:=e.layer) j b)=H ∧
    ¬ M.allowed ((e.after j).liftHist b) ∧ LeafLub (e.after j) b D)

theorem exact_receiver (H : e.layer.tree.Hist) (bad : e.Exit H) :
    ∃ D : CyclicNode M, Strict e.rank D.val ∧ e.Receipt H D.val := by
  classical
  rcases bad with ⟨h,fre,b,hh,fn,missing⟩ | ⟨j,b,hh,missing⟩
  · obtain ⟨xs,bfree,w⟩ := fn
    have nz : ∃ x : e.core.point, b.val x ∧ node x.val≠e.rank := by
      apply Classical.byContradiction; intro n
      have pb : e.Pure b := ⟨missing,fun x hx => Classical.byContradiction (fun neq => n ⟨x,hx,neq⟩)⟩
      exact bfree ⟨b,pb⟩ rfl
    obtain ⟨x,hx,ne⟩ := nz
    have base := cyclic_inside e.sat e.w e.cyclic x.property
    have jump : Strict e.rank (node x.val) :=
      ⟨base,fun back => ne ((node_iff e.sat).2 ⟨(sub_iff e.sat).1 back,(sub_iff e.sat).1 base⟩)⟩
    obtain ⟨r,cy,up,least,_⟩ := cut_receiver e.sat e.core b missing (Sub e.rank)
      (fun x hx => cyclic_trace_range e.sat e.w e.cyclic _ (e.core.lift_touch b) hx)
    exact ⟨⟨node r.x,r,rfl,cy⟩,lt_le jump (up x hx),.inl ⟨h,fre,b,hh,⟨xs,bfree,w⟩,missing,up,least⟩⟩
  · obtain ⟨x,hx⟩ := Attachment.hist_nonempty (e.after j).nonempty b
    obtain ⟨r,cy,up,least,_⟩ := cut_receiver e.sat (e.after j) b missing (Strict e.rank)
      (fun x hx => strict_trace_range e.sat e.w e.rank j.property.2 _ ((e.after j).lift_touch b) hx)
    exact ⟨⟨node r.x,r,rfl,cy⟩,lt_le (strict_inside e.sat _ _ _ x.property) (up x hx),
      .inr ⟨j,b,hh,missing,up,least⟩⟩

theorem finish_unique {h : e.restart.tree.Hist} {b c : e.core.frame.Hist} (hb : e.Finish h b)
    (hc : e.Finish h c) : b=c := by
  obtain ⟨xs,af,x⟩ := hb; obtain ⟨ys,bf,y⟩ := hc; exact (word_unique (x.trans y.symm)).2

theorem lub_uniq {A : Anchors M.tree} {b : A.frame.Hist} {D F : Node M}
    (d : LeafLub A b D) (f : LeafLub A b F) : D=F :=
  Subtype.ext (funext (fun x => propext ⟨d.2 _ f.1 x,f.2 _ d.1 x⟩))

theorem receipt_unique {H : e.layer.tree.Hist} {D F : Node M}
    (d : e.Receipt H D) (f : e.Receipt H F) : D=F := by
  rcases d with ⟨h,af,b,eq,done,_,ld⟩ | ⟨j,b,eq,_,ld⟩ <;>
    rcases f with ⟨k,bf,c,eq',done',_,lf⟩ | ⟨l,c,eq',_,lf⟩
  · have same := Attachment.realized_inj (eq.trans eq'.symm)
    cases same
    have leaf := e.finish_unique done done'
    cases leaf; exact lub_uniq ld lf
  · cases Attachment.realized_inj (eq.trans eq'.symm)
  · cases Attachment.realized_inj (eq.trans eq'.symm)
  · have same := Attachment.realized_inj (eq.trans eq'.symm)
    cases same; exact lub_uniq ld lf

end Entry

noncomputable def starter (sat : DomainSaturated M)
    (lc : ∀p : Occ M,∀ c : Cycle,Holds M c.schema p) (N : CyclicNode M) : Entry M := by
  let z := zero_from_original sat N lc
  let t := z.choose
  have nt : node t.x=N.val := z.choose_spec.1
  let ev := N.property.choose_spec.1
  let cv := N.property.choose_spec.2
  exact ⟨sat,t,before_in_cyclic sat cv (nt.trans ev.symm) (nt.trans ev.symm),(Iff.of_eq (congrArg (fun n => ZeroAt n (idx t)) nt)).2 z.choose_spec.2⟩

theorem starter_rank (sat : DomainSaturated M)
    (lc : ∀p : Occ M,∀ c : Cycle,Holds M c.schema p) (N : CyclicNode M) :
    (starter sat lc N).rank = N.val := (zero_from_original sat N lc).choose_spec.1

/-- The macroblocks and their advancing destinations are NOW actual source
constructions. Only the ordinary original local finite LC schemata at source
occurrences and the proved notion of three-domain saturation are inputs. -/
noncomputable def sourceMacro (sat : DomainSaturated M)
    (lc : ∀p : Occ M,∀ c : Cycle,Holds M c.schema p) : Macro.{u,u} M where
  frame N := (starter sat lc N).layer.tree
  nonempty N := (starter sat lc N).nonempty
  exit N b := (starter sat lc N).Exit b
  dest N b h := ((starter sat lc N).exact_receiver b h).choose
  progress N b h := starter_rank sat lc N ▸ ((starter sat lc N).exact_receiver b h).choose_spec.1

theorem source_dest_receipt (sat : DomainSaturated M) (lc : ∀p : Occ M,∀ c : Cycle,Holds M c.schema p)
    (N : CyclicNode M) (b : ((sourceMacro sat lc).frame N).Hist) (h : (sourceMacro sat lc).exit N b) :
    (starter sat lc N).Receipt b ((sourceMacro sat lc).dest N b h).val :=
  ((starter sat lc N).exact_receiver b h).choose_spec.2

theorem source_actual_exhausts (sat : DomainSaturated M) (lc : ∀p : Occ M,∀ c : Cycle,Holds M c.schema p)
    (N : CyclicNode M) (h : (blockSystem (sourceMacro sat lc) sat N).tree.Hist) :
    ∃ t : Address.Terminal _, Address.trace t = h := Address.all_actual h

end Ockhamist.Construction

