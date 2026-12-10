import Ockhamist.Absorption

/-! The guarded (FI) branch: arbitrary finite lists of nonempty regions
can be tested by an ordinary finite LC cycle. The first two labels are both
the guard; the remaining labels are guard ∧ test. Disjointness is unnecessary
for this instance because the first guard is active at every D point. -/
namespace Ockhamist

private def menuList (guard : Form) (xs : List Form) :=
  guard :: guard :: xs.map (.conj guard)

def regionCycle (guard : Form) (xs : List Form) : Cycle where
  size := (menuList guard xs).length
  positive := by simp [menuList]
  param j := (menuList guard xs)[j.val]

private theorem menu_cases {g : Form} {xs : List Form} (i : Fin (regionCycle g xs).size) :
    (regionCycle g xs).param i = g ∨ ∃ f ∈ xs, (regionCycle g xs).param i = .conj g f := by
  have h : (regionCycle g xs).param i ∈ menuList g xs := List.getElem_mem i.isLt
  rcases (by simpa only [menuList,List.mem_cons,or_self_left,List.mem_map] using h :
      (regionCycle g xs).param i = g ∨ ∃ f ∈ xs, Form.conj g f = (regionCycle g xs).param i) with eq | ⟨f,hf,e⟩
  · exact Or.inl eq
  · exact Or.inr ⟨f,hf,e.symm⟩

private theorem request_index {g f : Form} {xs : List Form} (hf : f ∈ xs) :
    ∃ i : Fin (regionCycle g xs).size, (regionCycle g xs).param i = .conj g f := by
  have hh : Form.conj g f ∈ menuList g xs := by
    unfold menuList; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hf))
  obtain ⟨j,bound,eq⟩ := List.mem_iff_getElem.mp hh
  exact ⟨⟨j,bound⟩,eq⟩

theorem guarded_finite_responses {M : Model} (S : Spectrum M) (D : S.Node)
    (kernel : KernelAccess S D) (g : Form) (guard : ExactGuard S D g)
    (p : Occ M) (pd : S.node p.x = D) (valid : ∀ c : Cycle, Holds M c.schema p)
    (xs : List Form) (hits : ∀ f ∈ xs, ∃ t : Occ M, S.node t.x = D ∧ Holds M f t) :
    ∃ k : Occ M, p.sameMoment k ∧ ∀ f ∈ xs, ∀ y, k.nonEarlier y → Holds M g y →
      ∃ z : Occ M, y.later z ∧ Holds M (.dia (.conj g f)) z := by
  let c := regionCycle g xs
  have spec (i : Fin c.size) :
      (∀ y, Holds M (c.param i) y → Holds M g y) ∧
      ∃ t : Occ M, S.node t.x = D ∧ Holds M (c.param i) t := by
    rcases menu_cases i with eq | ⟨f,hf,eq⟩
    · exact ⟨fun _ h => eq ▸ h,p,pd,eq ▸ guard.2.1 p pd⟩
    · obtain ⟨t,td,tf⟩ := hits f hf
      exact ⟨fun _ h => (show Holds M (.conj g f) _ from eq ▸ h).1,
        t,td,eq ▸ And.intro (guard.2.1 t td) tf⟩
  obtain ⟨k,pk,cover⟩ := original_LC_response c p (valid c) (by
    intro k pk y ky i yi
    obtain ⟨v,yv,vb⟩ := yi
    have gy : Holds M g y := (guard.1 yv).2 ((spec i).1 v vb)
    have kd : S.node k.x = D := pk ▸ pd
    have yd : S.node y.x = D := by
      rcases ky with rfl | ky
      · exact kd
      · rcases S.time_mono ky with e | e
        · exact e.symm.trans kd
        · exact (guard.2.2 y (kd ▸ e) gy).elim
    obtain ⟨t,td,tf⟩ := (spec (c.stepIx i 1)).2
    obtain ⟨v,z,yv,vz,_,zt⟩ := kernel y t yd td
    exact ⟨v,z,yv,vz,z,rfl,(zt _).2 tf⟩)
  refine ⟨k,pk,?_⟩
  intro f hf y ky gy
  let i₀ : Fin c.size := ⟨0,c.positive⟩
  have y0 : Holds M (c.label i₀) y := ⟨y,rfl,gy⟩
  obtain ⟨j,eq⟩ := request_index (g:=g) hf
  obtain ⟨z,yz,zj⟩ := cover y ky i₀ y0 j
  exact ⟨z,yz,(congrArg Form.dia eq) ▸ zj⟩

theorem guarded_all_responses {M : Model} (sat : DomainSaturated M) (S : Spectrum M) (D : S.Node)
    (kernel : KernelAccess S D) (g : Form) (guard : ExactGuard S D g)
    (p : Occ M) (pd : S.node p.x = D) (valid : ∀ c : Cycle, Holds M c.schema p) :
    ∃ k : Occ M, p.sameMoment k ∧ ∀ f, (∃ t : Occ M, S.node t.x = D ∧ Holds M f t) →
      ∀ y, k.nonEarlier y → Holds M g y → ∃ z, y.later z ∧ Holds M (.dia (.conj g f)) z := by
  classical
  let hits (f : Form) := ∃ t : Occ M, S.node t.x = D ∧ Holds M f t
  let regions (u : Form) := ∃ f, hits f ∧ u = .dia (.conj g f)
  let key (a : Form) := if h : regions a then h.choose else Form.bot
  have spec {u} (hu : regions u) : hits (key u) ∧ u = .dia (.conj g (key u)) := by
    simpa [key,hu] using hu.choose_spec
  obtain ⟨q,pq,r⟩ := global_responses_from_finite sat p g regions (by
    intro xs incl
    obtain ⟨k,pk,hr⟩ := guarded_finite_responses S D kernel g guard p pd valid (xs.map key) (by
      intro a ha; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (spec (incl b hb)).1)
    refine ⟨k,pk,fun u hu => ?_⟩
    rw [(spec (incl u hu)).2]
    exact hr _ (List.mem_map_of_mem hu))
  exact ⟨q,pq,fun f hf => r _ ⟨f,hf,rfl⟩⟩

end Ockhamist

