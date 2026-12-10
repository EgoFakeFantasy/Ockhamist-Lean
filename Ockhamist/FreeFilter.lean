import Ockhamist.Maximal

namespace Ockhamist.Foundation

structure TailFilter where
  large : (Nat → Prop) → Prop
  top : large (fun _ => True)
  up : ∀ {A B}, large A → (∀ n, A n → B n) → large B
  inter : ∀ {A B}, large A → large B → large (fun n => A n ∧ B n)
  proper : ¬ large (fun _ => False)
  tail : ∀ k, large (fun n => k ≤ n)

def leF (F G : TailFilter) := ∀ A, F.large A → G.large A
def ltF (F G : TailFilter) := leF F G ∧ ¬ leF G F

theorem ltF_ir (F : TailFilter) : ¬ ltF F F := fun h => h.2 h.1
theorem ltF_tr {F G H : TailFilter} (fg : ltF F G) (gh : ltF G H) : ltF F H :=
  ⟨fun A fa => gh.1 A (fg.1 A fa),fun hf => fg.2 (fun A ga => hf A (gh.1 A ga))⟩

theorem extFilter {F G : TailFilter} (fg : leF F G) (gf : leF G F) : F = G := by
  cases F with | mk F a b c d e =>
    cases G with | mk G h i j k l =>
      have eq : F = G := funext fun X => propext ⟨fg X,gf X⟩
      cases eq; rfl

def tails : TailFilter where
  large X := ∃ k, ∀ n, k ≤ n → X n
  top := ⟨0,fun _ _ => True.intro⟩
  up := fun ⟨k,h⟩ f => ⟨k,fun n hn => f n (h n hn)⟩
  inter := fun ⟨k,h⟩ ⟨l,g⟩ => ⟨max k l,fun n hn =>
    ⟨h n (Nat.le_trans (Nat.le_max_left _ _) hn),g n (Nat.le_trans (Nat.le_max_right _ _) hn)⟩⟩
  proper := fun ⟨k,h⟩ => h k (Nat.le_refl _)
  tail k := ⟨k,fun _ h => h⟩

def chainUnion {C : Pred TailFilter} (lin : LinearOn ltF C) (F₀ : TailFilter) (mem : C F₀) : TailFilter where
  large A := ∃ F, C F ∧ F.large A
  top := ⟨F₀,mem,F₀.top⟩
  up := fun ⟨F,h,f⟩ up => ⟨F,h,F.up f up⟩
  inter := by
    intro A B ⟨F,CF,hA⟩ ⟨G,CG,hB⟩
    rcases lin F G CF CG with rfl | fg | gf
    · exact ⟨F,CF,F.inter hA hB⟩
    · exact ⟨G,CG,G.inter (fg.1 _ hA) hB⟩
    · exact ⟨F,CF,F.inter hA (gf.1 _ hB)⟩
  proper := fun ⟨F,_,h⟩ => F.proper h
  tail k := ⟨F₀,mem,F₀.tail k⟩

def Positive (F : TailFilter) (A : Nat → Prop) := ∀ B, F.large B → ∃ i, B i ∧ A i

def insert (F : TailFilter) (A : Nat → Prop) (pos : Positive F A) : TailFilter where
  large X := ∃ Y, F.large Y ∧ ∀ n, Y n → A n → X n
  top := ⟨_,F.top,fun _ _ _ => True.intro⟩
  up := fun ⟨Y,hY,YX⟩ XZ => ⟨Y,hY,fun n yn an => XZ n (YX n yn an)⟩
  inter := fun ⟨Y,hy,yp⟩ ⟨Z,hz,zq⟩ => ⟨_,F.inter hy hz,fun n h an => ⟨yp n h.1 an,zq n h.2 an⟩⟩
  proper := by
    intro ⟨Y,hy,bad⟩
    obtain ⟨n,yn,an⟩ := pos Y hy
    exact bad n yn an
  tail k := ⟨_,F.tail k,fun _ h _ => h⟩

structure FreeUltra extends TailFilter where
  decideSet : ∀ A, large A ∨ large (fun n => ¬ A n)

theorem free_exists : Nonempty FreeUltra := by
  classical
  obtain ⟨F,mx⟩ := maximal_principle ltF ltF_ir (@ltF_tr) (by
    intro C lin
    by_cases h : ∃ F, C F
    · obtain ⟨f,hf⟩ := h
      let top := chainUnion lin f hf
      refine ⟨top,fun g hg => ?_⟩
      have inc : leF g top := fun A hA => ⟨g,hg,hA⟩
      by_cases rev : leF top g
      · exact Or.inl (extFilter inc rev)
      · exact Or.inr ⟨inc,rev⟩
    · exact ⟨tails,fun g cg => (h ⟨g,cg⟩).elim⟩)
  refine ⟨⟨F,fun A => ?_⟩⟩
  by_cases good : F.large A
  · exact Or.inl good
  · refine Or.inr (Classical.byContradiction ?_)
    intro no
    have pos : Positive F A := fun B hB => Classical.byContradiction (fun dis =>
      no (F.up hB (fun i bi ai => dis ⟨i,bi,ai⟩)))
    let H := insert F A pos
    have inc : leF F H := fun B hb => ⟨B,hb,fun _ h _ => h⟩
    have inclA : H.large A := ⟨_,F.top,fun _ _ an => an⟩
    exact mx H ⟨inc,fun rev => good (rev A inclA)⟩

noncomputable def freeUltra : FreeUltra := Classical.choice free_exists

theorem FreeUltra.neg_iff (U : FreeUltra) (A : Nat → Prop) :
    U.large (fun n => ¬ A n) ↔ ¬ U.large A := by
  constructor
  · intro neg a
    exact U.proper (U.up (U.inter neg a) (fun n h => h.1 h.2))
  · intro no; exact (U.decideSet A).resolve_left no

theorem FreeUltra.and_iff (U : FreeUltra) (A B : Nat → Prop) :
    U.large (fun n => A n ∧ B n) ↔ U.large A ∧ U.large B :=
  ⟨fun h => ⟨U.up h (fun _ a => a.1),U.up h (fun _ a => a.2)⟩,fun h => U.inter h.1 h.2⟩

theorem FreeUltra.or_iff (U : FreeUltra) (A B : Nat → Prop) :
    U.large (fun n => A n ∨ B n) ↔ U.large A ∨ U.large B := by
  classical
  constructor
  · intro h
    rcases U.decideSet A with ha | neg
    · exact Or.inl ha
    · exact Or.inr (U.up (U.inter h neg) (fun _ pair => pair.1.resolve_left pair.2))
  · rintro (h|h)
    · exact U.up h (fun _ a => Or.inl a)
    · exact U.up h (fun _ b => Or.inr b)

theorem FreeUltra.ae_congr (U : FreeUltra) {A B : Nat → Prop}
    (eq : U.large (fun n => A n ↔ B n)) : U.large A ↔ U.large B :=
  ⟨fun h => U.up (U.inter eq h) (fun _ t => t.1.1 t.2),
    fun h => U.up (U.inter eq h) (fun _ t => t.1.2 t.2)⟩

end Ockhamist.Foundation

