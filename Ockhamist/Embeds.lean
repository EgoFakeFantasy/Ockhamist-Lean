import Ockhamist.Suffix

namespace Ockhamist.Construction.Entry
open Canonical Temporal Cut Restart
universe u
variable {M : Model.{u}} (e : Entry M)

def stayCopy (b : e.core.frame.Hist) (f : ∀k,e.restart.branch k≠b) :
    FinalCopy b (stay b f) (fun x=>x.val) e.orgP where
  put x := ⟨.here x.val,x.property⟩
  here _ := rfl
  forward _ _ xy := .internal xy
  reflects := by
    rintro x ⟨z,hz⟩ xz; cases z with
    | next k z => exact (stay_next b f k z hz).elim
    | here y => cases xz with | internal xy => exact ⟨⟨y,hz⟩,xy,rfl⟩

def passCopy (k : e.restart.K) (h : e.restart.tree.Hist) :
    FinalCopy h (pass k h) e.orgP e.orgP where
  put x := ⟨.next k x.val,(pass_next _ _ _ _).2 ⟨rfl,x.property⟩⟩
  here _ := rfl
  forward _ _ xy := .deeper k xy
  reflects := by
    rintro x ⟨z,hz⟩ xz; cases xz with
    | deeper _ xy => exact ⟨⟨_,((pass_next _ _ _ _).1 hz).2⟩,xy,rfl⟩

def wordCopy (h : e.restart.tree.Hist) : (xs : List e.restart.K) →
      FinalCopy h (word xs h) e.orgP e.orgP
  | [] => ⟨id,fun _=>rfl,fun _ _ l=>l,fun _ z l=>⟨z,l,rfl⟩⟩
  | k::xs => (wordCopy h xs).comp (e.passCopy k (word xs h))

theorem wordPut (h : e.restart.tree.Hist) (xs : List e.restart.K) (x : Line h) :
    ((e.wordCopy h xs).put x).val=injectWord xs x.val := by
  induction xs with
  | nil => rfl
  | cons k xs ih => exact congrArg (Pt.next k) ih

def outerCopy (h : e.restart.tree.Hist) (f : ∀j,e.layer.branch j≠h) :
    FinalCopy h (Attachment.realized (.stay (S:=e.layer) h f)) e.orgP e.Origin where
  put x := ⟨.old x.val,x.property⟩
  here _ := rfl
  forward _ _ xy := .old xy
  reflects := by
    rintro x ⟨z,hz⟩ xz; cases xz with
    | old xy => exact ⟨⟨_,hz⟩,xy,rfl⟩
    | enter _ => exact False.elim hz

def strictCopy (j : e.layer.I) (h : (e.after j).frame.Hist) :
    FinalCopy h (Attachment.realized (.pass (S:=e.layer) j h)) (fun x=>x.val) e.Origin where
  put x := ⟨.kid j x.val,⟨x.val,x.property,rfl⟩⟩
  here _ := rfl
  forward _ _ xy := .kid xy
  reflects := by
    rintro x ⟨z,hz⟩ xz; cases xz with
    | kid xy => obtain ⟨y,hy,eq⟩ := hz; cases eq; exact ⟨⟨_,hy⟩,xy,rfl⟩

theorem free_good_word (b : e.core.frame.Hist) (f : ∀k,e.restart.branch k≠b) (xs : List e.restart.K) :
    ∀j,e.layer.branch j≠word xs (stay b f) := by
  intro j eq; exact j.property.1 ⟨xs,b,f,eq.symm⟩

theorem good_free (b : e.core.frame.Hist) (ok : M.allowed (e.core.liftHist b)) : ∀k,e.restart.branch k≠b := by
  rintro k eq; exact k.property.1 ((show k.val=b from eq) ▸ ok)

theorem accept_word (b : e.core.frame.Hist) (ok : M.allowed (e.core.liftHist b))
    (f : ∀k,e.restart.branch k≠b) (xs : List e.restart.K) :
    ¬ e.Exit (Attachment.realized (.stay (S:=e.layer) (word xs (stay b f)) (e.free_good_word b f xs))) := by
  rintro (⟨h,_,c,eq,⟨ys,g,hy⟩,missing⟩|⟨j,c,eq,_⟩)
  · cases Attachment.realized_inj eq
    have bc := (word_unique hy).2
    exact missing (bc ▸ ok)
  · cases Attachment.realized_inj eq

theorem accept_strict (j : e.layer.I) (b : (e.after j).frame.Hist) (ok : M.allowed ((e.after j).liftHist b)) :
    ¬ e.Exit (Attachment.realized (.pass (S:=e.layer) j b)) := by
  rintro (⟨h,_,c,eq,_,_⟩|⟨i,c,eq,missing⟩)
  · cases Attachment.realized_inj eq
  · cases Attachment.realized_inj eq; exact missing ok

end Ockhamist.Construction.Entry

