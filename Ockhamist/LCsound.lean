import Ockhamist.FairSound

namespace Ockhamist.Reynolds
open Foundation
universe u
variable {T : Tree.{u}}

theorem enum_cmp {f : Nat → T.Moment} (step : ∀n,T.lt (f n) (f (n+1))) (n m : Nat) :
    f n=f m ∨ T.lt (f n) (f m) ∨ T.lt (f m) (f n) := by
  rcases Nat.lt_trichotomy n m with nm|same|mn
  · exact .inr (.inl (nat_chain_lt step nm))
  · exact .inl (congrArg f same)
  · exact .inr (.inr (nat_chain_lt step mn))

/-- Switch a locally enabled cycle into an actual maximal history on which
every demand repeats cofinally where needed. The maximal fair part is
extended to a maximal time chain; an apparent unpaid tail demand would
give a strictly larger fair part, including beyond any limit point. -/
theorem fair_history (c : Cycle) (root : T.Moment) (L : Fin c.size → T.Moment → Prop)
    (next : ∀ x, (root=x ∨ T.lt root x) → ∀i,L i x → ∃y,T.lt x y ∧ L (c.stepIx i 1) y) :
    ∃ h : T.Hist, h.val root ∧ ∀ x, h.val x → (root=x ∨ T.lt root x) →
      ∀i,L i x → ∀j,∃y,h.val y ∧ T.lt x y ∧ L j y := by
  classical
  obtain ⟨C,fair,mx⟩ := fair_max root L
  let Q x := C x ∨ x=root
  have cq : T.Chain Q := by
    rintro x y (cx|rfl) (cy|rfl)
    · exact fair.1 cx cy
    · exact (fair.2.1 _ cx).elim (fun eq=>.inl eq.symm) (fun lt=>.inr (.inr lt))
    · exact (fair.2.1 _ cy).elim Or.inl (fun lt=>.inr (.inl lt))
    · exact .inl rfl
  obtain ⟨h,extend⟩ := full_chain_extension Q cq
  refine ⟨h,extend _ (.inr rfl),?_⟩
  intro x hx rx i ix j
  by_cases upper : ∃v,C v ∧ (x=v ∨ T.lt x v)
  · obtain ⟨v,cv,xv⟩ := upper
    obtain ⟨y,cy,vy,jy⟩ := fair.2.2 v cv j
    exact ⟨y,extend _ (.inl cy),xv.elim (fun eq=>eq ▸ vy) (fun xv=>T.trans xv vy),jy⟩
  · have past : ∀y,C y → T.lt y x := by
      intro y cy
      rcases h.property.1 hx (extend _ (.inl cy)) with xy|xy|yx
      · exact (upper ⟨y,cy,.inl xy⟩).elim
      · exact (upper ⟨y,cy,.inr xy⟩).elim
      · exact yx
    obtain ⟨f,fx,step,frequency⟩ := cycle_run c L root next x rx i ix
    let D y := C y ∨ ∃n,f n=y
    have climb (n : Nat) : x=f n ∨ T.lt x (f n) := by
      cases n with | zero=>exact .inl fx.symm | succ n=> exact .inr (fx ▸ nat_chain_lt step (Nat.zero_lt_succ n))
    have cross (v) (cv : C v) (n) : T.lt v (f n) :=
      (climb n).elim (fun eq=>eq ▸ past _ cv) (fun up=>T.trans (past _ cv) up)
    have fd : Fair root L D := by
      constructor
      · rintro y z (cy|⟨n,rfl⟩) (cz|⟨m,rfl⟩)
        · exact fair.1 cy cz
        · exact .inr (.inl (cross _ cy m))
        · exact .inr (.inr (cross _ cz n))
        · exact enum_cmp step n m
      constructor
      · rintro y (cy|⟨n,rfl⟩)
        · exact fair.2.1 _ cy
        · rcases climb n with eq|up
          · exact eq ▸ rx
          · exact .inr (rx.elim (fun eq=>eq ▸ up) (fun lt=>T.trans lt up))
      · rintro y (cy|⟨n,rfl⟩) k
        · obtain ⟨z,cz,yz,kz⟩ := fair.2.2 y cy k
          exact ⟨z,.inl cz,yz,kz⟩
        · obtain ⟨m,nm,km⟩ := frequency n k
          exact ⟨f m,.inr ⟨m,rfl⟩,nat_chain_lt step nm,km⟩
    have cx := mx D fd (fun _ cy=>Or.inl cy) x (.inr ⟨0,fx⟩)
    exact (T.irrefl _ (past _ cx)).elim

def CycleColour {M : Model.{u}} (c : Cycle) (i : Fin c.size) (x : M.tree.Moment) :=
  ∃p : Occ M,p.x=x ∧ Holds M (c.label i) p

theorem cycle_colour_at {M : Model.{u}} (c : Cycle) (i : Fin c.size) (p : Occ M) :
    CycleColour c i p.x ↔ Holds M (c.label i) p :=
  ⟨fun ⟨q,eq,yes⟩ => (dia_settled eq _).1 yes,fun yes=>⟨p,rfl,yes⟩⟩

theorem finite_LC_full_sound (c : Cycle) : FullValid.{u} c.schema := by
  intro M full p
  apply (holds_imp p _ _).2
  intro pre
  have next (x : M.tree.Moment) (root : p.x=x ∨ M.tree.lt p.x x) (i : Fin c.size)
      (ix : CycleColour c i x) : ∃y,M.tree.lt x y ∧ CycleColour c (c.stepIx i 1) y := by
    obtain ⟨q,qx,yes⟩ := ix
    have on : q.h.val p.x := root.elim (fun eq=>(eq.trans qx.symm) ▸ q.through)
      (fun lt=>ancestor_mem q.h (qx ▸ lt) q.through)
    let k : Occ M := ⟨p.x,q.h,q.allowed,on⟩
    have kq : k.nonEarlier q := root.elim (fun eq=>.inl (eq_of_occ (eq.trans qx.symm) rfl))
      (fun lt=>.inr ⟨rfl,qx ▸ lt⟩)
    have menu := (holds_gle k _).1 ((holds_boxD _ _ _).1 pre k rfl) q kq
    obtain ⟨v,qv,z,vz,cy⟩ := (holds_menu c true q).1 menu i yes
    exact ⟨z.x,(qv.symm.trans qx) ▸ vz.2,z,rfl,cy⟩
  obtain ⟨h,hp,success⟩ := fair_history c p.x (CycleColour c) next
  let k : Occ M := ⟨p.x,h,full h,hp⟩
  refine ⟨k,rfl,(holds_gle k _).2 ?_⟩
  intro q kq; apply (holds_menu c false q).2
  intro i yes
  have qh : q.h=h := kq.elim (fun e=>congrArg Occ.h e.symm) (fun f=>f.1.symm)
  have px : p.x=q.x ∨ M.tree.lt p.x q.x := kq.elim (fun e=>.inl (show k.x=q.x from congrArg Occ.x e)) (fun f=>.inr f.2)
  obtain ⟨y,hy,xy,col⟩ := success q.x (qh ▸ q.through) px i ((cycle_colour_at c i q).2 yes) (c.stepIx i 1)
  let r : Occ M := ⟨y,h,full h,hy⟩
  exact ⟨r,⟨qh,xy⟩,(cycle_colour_at c _ r).1 col⟩

end Ockhamist.Reynolds

