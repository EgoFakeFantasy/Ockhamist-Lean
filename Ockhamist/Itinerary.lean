import Ockhamist.Instants

namespace Ockhamist.Native.Unfold
open Kamp World
def active (o : World) : List World → World
  | [] => o | q::_ => q

/-- Reverse chronological list of a FINITE number of switches. A switch
at the current endpoint is never allowed when the new complete line has no
point strictly after the switch. No restriction on the order types of lines. -/
inductive Legal (o : World) : List World → Prop
  | nil : Legal o []
  | add {s} (ok : Legal o s) (q : World) (anchor : line (active o s) (time q))
        (above : ∀w,w∈s → before (time w) (time q)) (live : ∃z,lt q z) : Legal o (q::s)

noncomputable def cut (s : List World) (t : Instant) : List World :=
  s.filter (fun w => @decide (before (time w) t) (Classical.propDecidable _))

@[simp] theorem cut_nil (t) : cut [] t=[] := rfl
theorem cut_yes {w : World} {t} (s) (h : before (time w) t) :
    cut (w::s) t=w::cut s t := by classical simp [cut,h]
theorem cut_no {w : World} {t} (s) (h : ¬before (time w) t) :
    cut (w::s) t=cut s t := by classical simp [cut,h]
theorem mem_cut {s t w} : w∈cut s t ↔ w∈s ∧ before (time w) t := by classical simp [cut]
theorem cut_all {s : List World} {t} (h : ∀w,w∈s→before (time w) t) : cut s t=s := by
  induction s with
  | nil => rfl
  | cons w s ih => rw [cut_yes _ (h _ (.head _)),ih (fun a e=>h _ (.tail _ e))]
theorem cut_below {s : List World} {t u} (tu : before t u) : cut (cut s u) t=cut s t := by
  classical
  induction s with
  | nil => rfl
  | cons w s ih =>
    by_cases wt : before (time w) t
    · rw [cut_yes _ (trans wt tu),cut_yes _ wt,cut_yes _ wt,ih]
    · by_cases wu : before (time w) u
      · rw [cut_yes _ wu,cut_no _ wt,cut_no _ wt,ih]
      · rw [cut_no _ wu,cut_no _ wt,ih]
theorem cut_idem (s t) : cut (cut s t) t=cut s t :=
  cut_all (fun _ e=>(mem_cut.1 e).2)

theorem Legal.parent_live {o s} {q : World} (anchor : line (active o s) (time q))
    (live : ∃z,lt q z) : ∃u,line (active o s) u ∧ before (time q) u := by
  obtain ⟨x,c,eq⟩ := anchor
  have h : ¬term x := fun bad=>by obtain ⟨z,qz⟩ := live; exact terminal_agree (same.1 eq) bad _ qz
  have e : ∃z,lt x z := Classical.byContradiction (fun no=>h (fun _ lt=>no ⟨_,lt⟩))
  obtain ⟨z,xz⟩ := e
  exact ⟨_,⟨z,col_trans c (.inr (.inl xz)),rfl⟩,eq ▸ earlier xz⟩

theorem Legal.close {o s} (h : Legal o s) {t} (on : line (active o s) t) :
    Legal o (cut s t) ∧ line (active o (cut s t)) t := by
  classical
  induction h with
  | nil => exact ⟨.nil,on⟩
  | add old q anch ab live ih =>
    by_cases qt : before (time q) t
    · rw [cut_yes _ qt,cut_all (fun w ws=>trans (ab w ws) qt)]
      exact ⟨.add old q anch ab live,on⟩
    · rw [cut_no _ qt]; apply ih
      rcases total (at_self q) on with eq|lt|lt
      · exact eq ▸ anch
      · exact (qt lt).elim
      · exact down anch lt

/-- There is always a point of a coded line strictly beyond ALL its
switches, using the genuine future required of each split. -/
theorem Legal.visible {o s} (h : Legal o s) : ∃t,line (active o s) t ∧ cut s t=s := by
  cases h with
  | nil => exact ⟨_,at_self o,rfl⟩
  | add old q anch ab live =>
    obtain ⟨z,qz⟩ := live
    exact ⟨time z,⟨z,Or.inr (Or.inl qz),rfl⟩,cut_all (by
      intro w hw; rcases List.mem_cons.mp hw with rfl|e
      · exact earlier qz
      · exact trans (ab w e) (earlier qz))⟩

/-- Either the cutoff has all switches or the earliest omitted switch
is on its retained line and that very line has a strict future beyond it.
This precludes legal branches being proper initial portions at limit cuts. -/
theorem Legal.first_missing {o s} (h : Legal o s) (t : Instant) :
    s=cut s t ∨ ∃q,q∈s ∧ q∉cut s t ∧ line (active o (cut s t)) (time q) ∧
      ∃u,line (active o (cut s t)) u ∧ before (time q) u := by
  classical
  induction h with
  | nil => exact Or.inl rfl
  | add old q anch ab live ih =>
    by_cases qt : before (time q) t
    · rw [cut_yes _ qt,cut_all (fun w e=>trans (ab w e) qt)]
      exact .inl rfl
    · rw [cut_no _ qt]
      rcases ih with eq|⟨w,e,no,wo,afterw⟩
      · rw [←eq]; refine .inr ⟨q,List.Mem.head _,?_,anch,Legal.parent_live anch live⟩
        exact fun e=>ir _ (ab q e)
      · exact .inr ⟨w,.tail _ e,no,wo,afterw⟩

def weak (s t : Instant) := s=t ∨ before s t
theorem weak_trans {s t u : Instant} (st : weak s t) (tu : weak t u) : weak s u := by
  rcases st with rfl|a; exact tu
  rcases tu with rfl|b; exact .inr a; exact .inr (trans a b)

theorem Legal.root_before {o s} (ok : Legal o s) {t} (on : line (active o s) t)
    (all : ∀w,w∈s→before (time w) t) :
    ∃r,line o r ∧ weak r t ∧ cut s r=[] := by
  induction ok generalizing t with
  | nil => exact ⟨t,on,.inl rfl,rfl⟩
  | add old q anch ab live ih =>
    obtain ⟨r,ro,rq,empty⟩ := ih anch ab
    have qt := all q (.head _)
    have nq : ¬ before (time q) r := by intro qr; rcases rq with e|lt; exact ir _ (e ▸ qr); exact ir _ (trans qr lt)
    exact ⟨r,ro,weak_trans rq (.inr qt),(cut_no _ nq).trans empty⟩

end Ockhamist.Native.Unfold
