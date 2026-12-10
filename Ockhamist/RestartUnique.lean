import Ockhamist.RestartHist

namespace Ockhamist.Attachment
universe u
variable {S : System.{u}}

theorem realized_inj {a b : Label S} (eq : realized a=realized b) : a=b := by
  have mem (p : Point S) : a.support p ↔ b.support p := Iff.of_eq (congrArg (fun h : S.tree.Hist => h.val p) eq)
  cases a with
  | stay h f => cases b with
    | stay k g =>
      have hk : h=k := Subtype.ext (funext (fun x => propext (mem (.old x))))
      cases hk; rfl
    | pass i k =>
      obtain ⟨x,hx⟩ := hist_nonempty (S.inhabited i) k
      exact ((mem (.kid i x)).2 ⟨x,hx,rfl⟩).elim
  | pass i h => cases b with
    | stay k g =>
      obtain ⟨x,hx⟩ := hist_nonempty (S.inhabited i) h
      exact ((mem (.kid i x)).1 ⟨x,hx,rfl⟩).elim
    | pass j k =>
      obtain ⟨x,hx⟩ := hist_nonempty (S.inhabited i) h
      obtain ⟨y,_,e⟩ := (mem (.kid i x)).1 ⟨x,hx,rfl⟩
      cases e
      have same : h=k := Subtype.ext (funext (fun x => propext
        ⟨fun h' => by obtain ⟨y,hy,eq⟩ := (mem (.kid i x)).1 ⟨x,h',rfl⟩; cases eq; exact hy,
         fun h' => by obtain ⟨y,hy,eq⟩ := (mem (.kid i x)).2 ⟨x,h',rfl⟩; cases eq; exact hy⟩))
      cases same; rfl

end Ockhamist.Attachment

namespace Ockhamist.Restart
universe u
variable {S : Spec.{u}}

theorem tree_ne : Nonempty S.tree.Moment := S.nonempty.elim (fun x => ⟨.here x⟩)

theorem stay_inj {a b : S.T.Hist} {af bf} (eq : stay a af=stay b bf) : a=b :=
  Subtype.ext (funext (fun x => congrArg (fun h : S.tree.Hist => h.val (.here x)) eq))

theorem stay_not_pass (b : S.T.Hist) (bf) (k : S.K) (t : S.tree.Hist) : stay b bf≠pass k t := by
  intro eq
  obtain ⟨x,hx⟩ := Attachment.hist_nonempty tree_ne t
  have h := (pass_next k t k x).2 ⟨rfl,hx⟩
  exact stay_next _ _ _ _ ((Iff.of_eq (congrArg (fun h : S.tree.Hist => h.val (.next k x)) eq)).2 h)

theorem pass_inj {i j : S.K} {p q : S.tree.Hist} (eq : pass i p=pass j q) : i=j ∧ p=q := by
  have mem (x) := Iff.of_eq (congrArg (fun h : S.tree.Hist => h.val (.next i x)) eq)
  obtain ⟨x,hx⟩ := Attachment.hist_nonempty tree_ne p
  have ij := ((pass_next _ _ _ _).1 ((mem x).1 ((pass_next _ _ _ _).2 ⟨rfl,hx⟩))).1
  cases ij
  exact ⟨rfl,Subtype.ext (funext (fun x => propext (by
    have h := ((pass_next i p i x).symm.trans ((mem x).trans (pass_next i q i x)))
    exact ⟨fun a => (h.1 ⟨rfl,a⟩).2,fun b => (h.2 ⟨rfl,b⟩).2⟩)))⟩

theorem word_unique {xs ys : List S.K} {a b : S.T.Hist} {af bf}
    (eq : word xs (stay a af)=word ys (stay b bf)) : xs=ys ∧ a=b := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact ⟨rfl,stay_inj eq⟩
    | cons j tail => exact (stay_not_pass a af _ _ eq).elim
  | cons i tail ih => cases ys with
    | nil => exact (stay_not_pass b bf _ _ eq.symm).elim
    | cons j ys =>
      obtain ⟨ij,tt⟩ := pass_inj eq
      obtain ⟨tu,ab⟩ := ih tt
      cases ij; cases tu; exact ⟨rfl,ab⟩

theorem unfold_stream (s : Nat → S.K) : endlessHist s=pass (s 0) (endlessHist (fun n => s (n+1))) := by
  apply Subtype.ext; funext p; apply propext
  cases p with
  | here x => exact Iff.rfl
  | next k y => exact (pass_next (s 0) (endlessHist (fun n => s (n+1))) k y).symm

theorem no_finite_stream (s : Nat → S.K) : Endless (endlessHist s) := by
  rintro ⟨xs,b,free,eq⟩
  induction xs generalizing s with
  | nil => exact stay_not_pass b free _ _ (eq.trans (unfold_stream s))
  | cons k xs ih => exact ih _ (pass_inj (eq.trans (unfold_stream s))).2

/-- Point- and history-wise labels need the actual physical origin, rather
than a separately chosen equal-colour representative. -/
def origin : Pt S → S.T.Moment
  | .here x => x
  | .next _ p => origin p

def injectWord : List S.K → Pt S → Pt S
  | [],p => p
  | k::xs,p => .next k (injectWord xs p)

theorem word_meets {xs : List S.K} {h : S.tree.Hist} {p : Pt S} :
    (word xs h).val (injectWord xs p) ↔ h.val p := by
  induction xs with
  | nil => exact Iff.rfl
  | cons k xs ih => exact (pass_next _ _ _ _).trans ((and_iff_right rfl).trans ih)

theorem word_every_point (p : Pt S) : ∃ xs x, injectWord xs (.here x)=p := by
  induction p with
  | here x => exact ⟨[],x,rfl⟩
  | next k p ih => obtain ⟨xs,x,rfl⟩ := ih; exact ⟨k::xs,x,rfl⟩

end Ockhamist.Restart

