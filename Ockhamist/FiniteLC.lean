import Ockhamist.Saturation

/-! The ordinary finite LC schema, with its historical possibility prefixes;
no new infinitary schema. The response is one designated history, which
need not be full. A parameter may repeat (in particular LC₂[b,b]). -/
namespace Ockhamist

def Form.imp (a b : Form) : Form := .neg (.conj a (.neg b))
def Form.boxD (d : Domain) (a : Form) : Form := .neg (d.modal (.neg a))
def Form.gle (a : Form) : Form := .conj a (Form.boxD .f a)

theorem holds_imp {M : Model} (p : Occ M) (a b : Form) :
    Holds M (a.imp b) p ↔ (Holds M a p → Holds M b p) := by
  change (¬(Holds M a p ∧ ¬ Holds M b p)) ↔ _
  exact ⟨fun h ha => Classical.byContradiction (fun hb => h ⟨ha,hb⟩), fun f h => h.2 (f h.1)⟩

theorem holds_boxD {M : Model} (p : Occ M) (d : Domain) (a : Form) :
    Holds M (Form.boxD d a) p ↔ ∀ q, d.reach p q → Holds M a q := by
  change (¬ Holds M (d.modal (.neg a)) p) ↔ _
  rw [d.holds_modal]
  exact ⟨fun h q pq => Classical.byContradiction (fun nq => h ⟨q,pq,nq⟩),
    fun h ⟨q,pq,nq⟩ => nq (h q pq)⟩

def Occ.nonEarlier {M : Model} (p q : Occ M) := p = q ∨ p.later q

theorem later_trans {M : Model} {p q r : Occ M} (a : p.later q) (b : q.later r) : p.later r :=
  ⟨a.1.trans b.1,M.tree.trans a.2 b.2⟩

theorem le_lt_later {M : Model} {p q r : Occ M} (a : p.nonEarlier q) (b : q.later r) :
    p.later r := a.elim (fun e => e ▸ b) (fun h => later_trans h b)

theorem le_le_later {M : Model} {p q r : Occ M} (a : p.nonEarlier q) (b : q.nonEarlier r) :
    p.nonEarlier r := b.elim (fun e => e ▸ a) (fun h => Or.inr (le_lt_later a h))

theorem holds_gle {M : Model} (p : Occ M) (a : Form) :
    Holds M a.gle p ↔ ∀ q, p.nonEarlier q → Holds M a q := by
  change (Holds M a p ∧ Holds M (Form.boxD .f a) p) ↔ _
  rw [holds_boxD]
  exact ⟨fun h q e => e.elim (fun eq => eq ▸ h.1) (h.2 q),
    fun f => ⟨f p (Or.inl rfl),fun q pq => f q (Or.inr pq)⟩⟩

structure Cycle where
  size : Nat
  positive : 0 < size
  param : Fin size → Form

def Cycle.stepIx (c : Cycle) (i : Fin c.size) (k : Nat) : Fin c.size :=
  ⟨(i.val+k)%c.size,Nat.mod_lt _ c.positive⟩

def Cycle.label (c : Cycle) (i : Fin c.size) : Form := .dia (c.param i)

def Cycle.menu (c : Cycle) (switching : Bool) : Form :=
  .allOf ((List.finRange c.size).map fun i =>
    (c.label i).imp <| if switching then .dia (.future (c.label (c.stepIx i 1)))
                       else .future (c.label (c.stepIx i 1)))

def Cycle.schema (c : Cycle) : Form :=
  (Form.boxD .c ((c.menu true).gle)).imp (.dia ((c.menu false).gle))

theorem stepIx_zero (c : Cycle) (i : Fin c.size) : c.stepIx i 0 = i :=
  Fin.ext (by simp [Cycle.stepIx,Nat.mod_eq_of_lt i.isLt])

theorem stepIx_succ (c : Cycle) (i : Fin c.size) (k : Nat) :
    c.stepIx (c.stepIx i k) 1 = c.stepIx i (k+1) := by
  apply Fin.ext
  simp [Cycle.stepIx,Nat.mod_add_mod,Nat.add_assoc]

theorem cycle_positive_hit (c : Cycle) (i j : Fin c.size) :
    ∃ k, c.stepIx i (k+1) = j := by
  let k := c.size - (i.val+1) + j.val
  have eta : i.val+(k+1) = c.size+j.val := by dsimp [k]; have := i.isLt; omega
  refine ⟨k,Fin.ext ?_⟩
  change (i.val+(k+1))%c.size = j.val
  rw [eta,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt]

theorem holds_menu {M : Model} (c : Cycle) (sw : Bool) (p : Occ M) :
    Holds M (c.menu sw) p ↔ ∀ i, Holds M (c.label i) p →
      Holds M (if sw then .dia (.future (c.label (c.stepIx i 1)))
                     else .future (c.label (c.stepIx i 1))) p := by
  unfold Cycle.menu
  rw [holds_allOf]
  simp only [List.forall_mem_map, List.mem_finRange, true_implies, holds_imp]

/-- Semantic content of the actual finite schema. Switched histories occur
only in the antecedent and not in traversal of the consequent. -/
theorem original_LC_response {M : Model} (c : Cycle) (p : Occ M)
    (valid : Holds M c.schema p)
    (switchWitness : ∀ k : Occ M, p.sameMoment k → ∀ y, k.nonEarlier y →
      ∀ i, Holds M (c.label i) y → ∃ h z : Occ M, y.sameMoment h ∧
          h.later z ∧ Holds M (c.label (c.stepIx i 1)) z) :
    ∃ k : Occ M, p.sameMoment k ∧ ∀ y, k.nonEarlier y →
      ∀ i, Holds M (c.label i) y → ∀ j, ∃ z : Occ M, y.later z ∧ Holds M (c.label j) z := by
  have antecedent : Holds M (Form.boxD .c ((c.menu true).gle)) p :=
    (holds_boxD _ _ _).2 (fun k pk => (holds_gle _ _).2 (fun y ky =>
      (holds_menu c true y).2 (fun i hi => by
        obtain ⟨h,z,yh,hz,za⟩ := switchWitness k pk y ky i hi
        exact ⟨h,yh,z,hz,za⟩)))
  obtain ⟨k,pk,allk⟩ := (holds_imp _ _ _).1 valid antecedent
  refine ⟨k,pk,?_⟩
  intro y ky i iy j
  have walk : ∀ n, ∃ z : Occ M, y.later z ∧ Holds M (c.label (c.stepIx i (n+1))) z := by
    intro n; induction n with
    | zero =>
      exact (holds_menu c false y).1 ((holds_gle k _).1 allk y ky) i iy
    | succ n ih =>
      obtain ⟨z,yz,za⟩ := ih
      have kz : k.nonEarlier z := Or.inr (le_lt_later ky yz)
      obtain ⟨w,zw,wa⟩ := (holds_menu c false z).1 ((holds_gle k _).1 allk z kz) _ za
      exact ⟨w,later_trans yz zw,(stepIx_succ c i (n+1)) ▸ wa⟩
  obtain ⟨n,eq⟩ := cycle_positive_hit c i j
  exact eq ▸ walk n

/-- Use saturation of the actual current C domain for arbitrarily many
requests. No infinite conjunction is an object-language formula. -/
theorem global_responses_from_finite {M : Model} (sat : DomainSaturated M)
    (p : Occ M) (D : Form) (regions : Form → Prop)
    (fin : ∀ xs : List Form, (∀ u ∈ xs, regions u) →
      ∃ q : Occ M, p.sameMoment q ∧ ∀ u ∈ xs, ∀ y, q.nonEarlier y →
        Holds M D y → ∃ z, y.later z ∧ Holds M u z) :
    ∃ q : Occ M, p.sameMoment q ∧ ∀ u, regions u → ∀ y, q.nonEarlier y →
        Holds M D y → ∃ z, y.later z ∧ Holds M u z := by
  classical
  let resp (u : Form) := (D.imp (.future u)).gle
  let Γ (a : Form) := ∃ u, regions u ∧ a = resp u
  let key (a : Form) := if h : Γ a then h.choose else Form.bot
  have spec {a} (ha : Γ a) : regions (key a) ∧ a = resp (key a) := by
    simpa [key,ha] using ha.choose_spec
  obtain ⟨q,pq,allq⟩ := sat .c p Γ (by
    intro L incl
    obtain ⟨q,pq,r⟩ := fin (L.map key) (by
      intro u hu; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      exact (spec (incl a ha)).1)
    refine ⟨q,pq,fun a ha => ?_⟩
    rw [(spec (incl a ha)).2]
    exact (holds_gle q _).2 (fun y qy => (holds_imp y _ _).2 (r _ (List.mem_map_of_mem ha) y qy)))
  refine ⟨q,pq,fun u hu y qy => ?_⟩
  exact (holds_imp y _ _).1 ((holds_gle q _).1 (allq (resp u) ⟨u,hu,rfl⟩) y qy)

end Ockhamist

