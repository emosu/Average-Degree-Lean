import V6.Moved
import V6.MaskBase
import V6.FanLink
namespace V6.Color
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {D : ℕ} {P Q R : Color V D} {x y w t v u r s : V}
    {i j k c a b : Fin D} {S : Finset (Fin D)}


variable [Fintype V]

/-- The component of t is off the protected path. A change there,
then two changes at x, frees c and j at x and k at w,t. -/
theorem redirect (h : Blank Q x w)
    (ck : c ≠ k) (cj : c ≠ j) (jk : j ≠ k)
    (xt : x ≠ t) (wt : w ≠ t) (xu : x ≠ u) (wu : w ≠ u)
    (xk : Q.miss x k) (xj : Q.miss x j) (wc : Q.miss w c) (tc : Q.miss t c)
    (ev : Q.edge v u c) (uj : Q.miss u j) (path : Q.link c k x v)
    (sc : c ∈ S) (sj : j ∈ S) (sk : k ∈ S) :
    ∃ R : Color V D, SamePart S R Q ∧ R.miss x c ∧ R.miss x j ∧
      R.miss w k ∧ R.miss t k ∧ R.edge v u c ∧ R.miss u j := by
  have h1 : Q.link c k x w := link_flip.mp (h.block.linked h.ne h.empty xk wc)
  have toff := Mask.exclude ck h1 h.ne xt wt (.inr xk) (.inl wc) (.inl tc)
  have tx : ¬ Q.link c k t x := fun a => toff (link_symm a)
  have tw : ¬ Q.link c k t w := fun a => toff (h1.trans (link_symm a))
  have tv : ¬ Q.link c k t v := fun a => toff (path.trans (link_symm a))
  let A := Q.change c k t
  have ha : Blank A x w := h.transfer fun _ _ => change_adj
  have axk : A.miss x k := Mask.away xk tx
  have axj : A.miss x j := Mask.away xj tx
  have awc : A.miss w c := Mask.away wc tw
  have atk : A.miss t k := Mask.right tc (.refl)
  have auj : A.miss u j := Mask.unchanged uj cj.symm jk
  have ae : A.edge v u c := by unfold A; rwa [change_edge,if_neg tv]
  have h2 : A.link c j x w := link_flip.mp (ha.block.linked ha.ne ha.empty axj awc)
  have off := Mask.exclude cj h2 ha.ne xu wu (.inr axj) (.inl awc) (.inr auj)
  let B := A.change c j x
  have hb : Blank B x w := ha.transfer fun _ _ => change_adj
  have bxc : B.miss x c := Mask.left axj (.refl)
  have bxk : B.miss x k := Mask.unchanged axk ck.symm jk.symm
  have bwj : B.miss w j := Mask.right awc h2
  have btk : B.miss t k := Mask.unchanged atk ck.symm jk.symm
  have buj : B.miss u j := Mask.away auj off
  have be : B.edge v u c := by
    apply B.symm
    unfold B
    rw [change_edge,if_neg off]
    exact A.symm ae
  have h3 : B.link j k x w := link_flip.mp (hb.block.linked hb.ne hb.empty bxk bwj)
  let R := B.change j k x
  have hs1 : SamePart S A Q := same_change sc sk
  have hs2 : SamePart S B A := same_change sc sj
  have hs3 : SamePart S R B := same_change sj sk
  refine ⟨R,hs3.trans (hs2.trans hs1), Mask.unchanged bxc cj ck, Mask.left bxk (.refl),
    Mask.right bwj h3, Row.step_preserves jk hb.ne bxk bwj h3 xt wt btk, ?_,
    Row.step_preserves jk hb.ne bxk bwj h3 xu wu buj⟩
  unfold R
  rwa [change_edge, Equiv.swap_apply_of_ne_of_ne cj ck, ite_self]

/-- Apply a recoloring of the three protected classes after the other
move. The final contradiction is a two-spoke fan. -/
theorem close_move (h : Blank Q x v) (hd : Q.deg x v v ≤ D) (e : Q.edge w t c)
    (hs : SamePart S R (Q.cut w t))
    (sc : c ∈ S) (sj : j ∈ S) (sk : k ∈ S)
    (ck : c ≠ k) (jk : j ≠ k)
    (xc : R.miss x c) (xj : R.miss x j) (wk : R.miss w k) (tk : R.miss t k)
    (ev : R.edge v u c) (uj : R.miss u j) : False := by
  obtain ⟨B,hb,ha⟩ := splice hs
  obtain ⟨T,ht,he⟩ := restore (show Q.adj w t from ⟨_,e⟩) hb
    ((ha.miss sk).mpr wk) ((ha.miss sk).mpr tk)
  have ht' : Blank T x v := h.transfer ht
  have miss {i : Fin D} (hi : i ∈ S) (ne : i ≠ k) {r : V} (m : R.miss r i) : T.miss r i := by
    rintro ⟨s,a⟩
    exact m ⟨s,(ha r s i hi).mp ((he r s i ne).mp a)⟩
  have et := (he v u c ck).mpr ((ha v u c sc).mpr ev)
  have fan : T.reach x v u := reach_start.extend (miss sc ck xc) et
  have other : ∃ i, T.miss v i := by
    have de : T.deg x v v = Q.deg x v v := by
      unfold deg
      rw [show T.aug x v v = Q.aug x v v by funext s; simp [aug,ht]]
    exact exists_miss_end ht'.empty (de.le.trans hd)
  obtain ⟨i,mi⟩ := other
  have eq := fan.same reach_start ht'.block ht'.ne ht'.empty (miss sj jk uj) (miss sj jk xj) mi
  subst u
  exact ht'.empty ⟨_,T.symm et⟩

end
end V6.Color
