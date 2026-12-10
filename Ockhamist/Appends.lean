import Ockhamist.Address

namespace Ockhamist.Address
open Foundation
universe u
variable {R : Rules}

theorem Next.prefix {a b : Addr R} {e} (h : Next a b e) : Prefix a b :=
  h.cut_eq ▸ cut_prefix b e
theorem Next.proper {a b : Addr R} {e} (h : Next a b e) : a ≠ b :=
  fun eq => h.not_mem (eq ▸ h.mem)
theorem Next.legal {a b : Addr R} {e} (h : Next a b e) : R.legal a.val e := by
  have ok := b.property.ok e h.mem
  exact h.cut_eq ▸ (show R.legal (cut b e).val e from ok)
theorem Next.middle {a b c : Addr R} {e} (h : Next a c e) (bc : Prefix b c)
    (eb : b.val e) : Next a b e :=
  ⟨eb,(cut_prefix_eq bc eb).trans h.cut_eq⟩

/-- Every legal upper exit has a successor address. Used in the classification
to exclude histories which apparently stop on an unfilled exit. -/
def append (a : Addr R) (e : R.E) (valid : R.legal a.val e) (high : Beyond R.lt a.val e) : Addr R := by
  let D := fun x => a.val x ∨ x=e
  refine ⟨D,⟨?_,?_,?_⟩⟩
  · intro x y hx hy
    rcases hx with hx|rfl <;> rcases hy with hy|rfl
    · exact a.property.lin x y hx hy
    · exact .inr (.inl (high _ hx))
    · exact .inr (.inr (high _ hy))
    · exact .inl rfl
  · intro V inc ex
    classical
    by_cases inter : ∃ x, V x ∧ a.val x
    · obtain ⟨m,⟨vm,am⟩,min⟩ := a.property.min (fun x => V x ∧ a.val x) (fun _ h => h.2) inter
      refine ⟨m,vm,fun y vy ym => ?_⟩
      rcases inc y vy with ay|rfl
      · exact min _ ⟨vy,ay⟩ ym
      · exact R.ir _ (R.tr ym (high _ am))
    · obtain ⟨x,vx⟩ := ex
      have only (y) (vy : V y) : y=e := (inc y vy).resolve_left (fun ay => inter ⟨y,vy,ay⟩)
      exact ⟨x,vx,fun y vy l => R.ir e (by simpa only [only y vy,only x vx] using l)⟩
  · intro x hx
    rcases hx with ax|rfl
    · have s : Seg R.lt D x = Seg R.lt a.val x := funext fun y => propext
        ⟨fun h => ⟨h.1.resolve_right (fun eq => R.ir x (R.tr (high x ax) (eq ▸ h.2))),h.2⟩,fun h => ⟨.inl h.1,h.2⟩⟩
      rw [s]; exact a.property.ok x ax
    · have s : Seg R.lt D x = a.val := funext fun y => propext
        ⟨fun h => h.1.resolve_right (fun eq => R.ir x (eq ▸ h.2)),fun ay => ⟨.inl ay,high y ay⟩⟩
      rw [s]; exact valid

theorem next_append (a : Addr R) (e : R.E) (valid : R.legal a.val e) (high : Beyond R.lt a.val e) :
    Next a (append a e valid high) e := by
  refine ⟨.inr rfl,Subtype.ext (funext (fun y => propext ⟨?_,?_⟩))⟩
  · intro h; exact h.1.resolve_right (fun eq => R.ir e (eq ▸ h.2))
  · intro h; exact ⟨.inl h,high _ h⟩

theorem compare_previous {a b c : Addr R} {e f} (x : Next a c e) (y : Next b c f) :
    (a=b ∧ e=f) ∨ Next a b e ∨ Next b a f := by
  rcases c.property.lin e f x.mem y.mem with rfl|ef|fe
  · exact .inl ⟨x.cut_eq.symm.trans y.cut_eq,rfl⟩
  · apply Or.inr (Or.inl _)
    exact x.middle y.prefix (y.cut_eq ▸ (show (cut c f).val e from ⟨x.mem,ef⟩))
  · apply Or.inr (Or.inr _)
    exact y.middle x.prefix (x.cut_eq ▸ (show (cut c e).val f from ⟨y.mem,fe⟩))

end Ockhamist.Address

