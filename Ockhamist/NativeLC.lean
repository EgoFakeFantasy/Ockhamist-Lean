import Ockhamist.Native

namespace Ockhamist.Native
universe u
variable {M : Model.{u}}

def Agrees (a : Fm) (b : Form) := ∀p : Occ M,Sat a p ↔ Holds M b p

theorem poss_congr (d : Domain) {a : Fm} {b : Form} (e : Agrees (M:=M) a b) :
    Agrees (M:=M) (Fm.poss d a) (d.modal b) := fun p=>
  (sat_poss _ _ p).trans ((exists_congr (fun q => and_congr Iff.rfl (e q))).trans (d.holds_modal _ _).symm)

theorem box_congr (d : Domain) {a : Fm} {b : Form} (e : Agrees (M:=M) a b) :
    Agrees (M:=M) (Fm.box d a) (Form.boxD d b) := fun p=>
  (holds_boxD p d a.tr).trans ((forall_congr' (fun q => imp_congr_right (fun _ => e q))).trans (holds_boxD p d b).symm)

theorem imp_congr {a c : Fm} {b d : Form} (e : Agrees (M:=M) a b) (f : Agrees (M:=M) c d) :
    Agrees (M:=M) (a.imp c) (b.imp d) := fun p => (holds_imp p _ _).trans
      ((_root_.imp_congr (e p) (f p)).trans (holds_imp p _ _).symm)

theorem gle_congr {a : Fm} {b : Form} (e : Agrees (M:=M) a b) : Agrees (M:=M) a.gle b.gle :=
  fun p=> and_congr (e p) (box_congr .f e p)

theorem native_cycle_bridge (n : Nat) (pos : 0<n) (a : Fin n → Fm) (b : Fin n → Form)
    (e : ∀j,Agrees (M:=M) (a j) (b j)) :
    Agrees (M:=M) (NativeCycle.schema ⟨n,pos,a⟩) (Cycle.schema ⟨n,pos,b⟩) := by
  let c := NativeCycle.mk n pos a
  let v := Cycle.mk n pos b
  have labels (j : Fin n) : Agrees (M:=M) (c.label j) (v.label j) := poss_congr .c (e j)
  have menu (sw : Bool) : Agrees (M:=M) (c.menu sw) (v.menu sw) := by
    intro p
    unfold NativeCycle.menu
    rw [sat_all,holds_menu]
    simp only [List.forall_mem_map,List.mem_finRange,true_implies]
    have one (j : Fin n) : Agrees (M:=M)
        (if sw then Fm.poss .c (Fm.poss .f (c.label (c.next j))) else Fm.poss .f (c.label (c.next j)))
        (if sw then Form.dia (.future (v.label (v.stepIx j 1))) else .future (v.label (v.stepIx j 1))) := by
      cases sw
      · exact poss_congr .f (labels _)
      · exact poss_congr .c (poss_congr .f (labels _))
    apply forall_congr'; intro j
    exact (holds_imp p _ _).trans (_root_.imp_congr (labels j p) (one j p))
  exact imp_congr (box_congr .c (gle_congr (menu true))) (poss_congr .c (gle_congr (menu false)))

theorem quoted_cycle {M : Model} (c : Cycle) (p : Occ M) :
    Sat (NativeCycle.quote c).schema p ↔ Holds M c.schema p :=
  native_cycle_bridge c.size c.positive (fun j=>Fm.quote (c.param j)) c.param (fun j=>sat_quote _) p

theorem cycle_sound (c : NativeCycle) (M : Model.{u}) (full : M.Full) (p : Occ M) : Sat c.schema p :=
  (native_cycle_bridge c.size c.pos c.param (fun j=>(c.param j).tr) (M:=M) (fun _ _=>Iff.rfl) p).2
    (Reynolds.finite_LC_full_sound c.comp M full p)

end Ockhamist.Native

