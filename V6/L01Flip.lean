import V6.LCount
import Mathlib.Data.Finset.Sigma

/-! Interchanges with the unique additional palette color. The path
joining the blank endpoints protects both missing sets. -/
namespace V6.LCount
open Color Graph Graph.Chain Loss Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {Q : Space P x y} {a e b i : Fin D}

theorem away (h : Q.val.Blank x y) (tx : t ≠ x) (ty : t ≠ y)
    (mi : Q.val.miss x i) (me : Q.val.miss y e)
    (mt : Q.val.miss t i ∨ Q.val.miss t e) : ¬ Q.val.touches x y i e t := by
  have ie : i ≠ e := by rintro rfl; exact h.block.disj h.ne h.empty mi me
  have xy := h.block.linked h.ne h.empty mi me
  have n : ¬ Q.val.link i e x t := by
    intro xt
    exact (third ie h.ne (.inl mi) (.inr me) mt xy xt).elim tx ty
  exact fun g => n (g.elim link_symm (fun u => xy.trans (link_symm u)))

theorem flip_eta (h : Q.val.Blank x y) (tx : t ≠ x) (ty : t ≠ y)
    (mi : Q.val.miss x i) (me : Q.val.miss y e)
    (mt : Q.val.miss t i ∨ Q.val.miss t e) :
    let R := (flipAt i e t Q).val
    (∀ z a, R.edge y z a ↔ Q.val.edge y z a) ∧
    (∀ w, R.edge w t i ↔ Q.val.edge w t e) ∧
    (∀ w, R.edge w t e ↔ Q.val.edge w t i) ∧
    (R.miss t i ↔ Q.val.miss t e) ∧ (R.miss t e ↔ Q.val.miss t i) ∧
    (∀ u v j, j ≠ i → j ≠ e → (R.edge u v j ↔ Q.val.edge u v j)) := by
  have n := away h tx ty mi me mt
  have ny : ¬ Q.val.link i e t y := fun u => n (.inr u)
  let R := (flipAt i e t Q).val
  have f {j} {w} : R.edge w t j ↔ Q.val.edge w t (Equiv.swap i e j) := by
    have g : R.edge t w j ↔ Q.val.edge t w (Equiv.swap i e j) := by
      rw [show R = Q.val.change i e t by exact (flip_val Q).trans (if_neg n),
        change_edge,if_pos (show Q.val.link i e t t from .refl)]
    exact ⟨fun a => Q.val.symm (g.mp (R.symm a)),fun a => R.symm (g.mpr (Q.val.symm a))⟩
  intro S
  have hS : S = Q.val.change i e t := by exact (flip_val Q).trans (if_neg n)
  refine ⟨fun u j => ?_,fun w => ?_,fun w => ?_,?_,?_,fun u v j ji je => ?_⟩
  · rw [hS,change_edge,if_neg ny]
  · simpa only [Equiv.swap_apply_left] using (f (w := w) (j := i))
  · simpa only [Equiv.swap_apply_right] using (f (w := w) (j := e))
  · rw [hS,change_miss, if_pos (show Q.val.link i e t t from .refl),Equiv.swap_apply_left]
  · rw [hS,change_miss, if_pos (show Q.val.link i e t t from .refl),Equiv.swap_apply_right]
  · rw [hS,change_edge,Equiv.swap_apply_of_ne_of_ne ji je,ite_self]
def common (Q : Space P x y) (t : V) := P.missing x ∩ Q.val.missing t

def seenA (Q : Space P x y) (t : V) := (Q.val.missing t)ᶜ

theorem common_many (h : AtT G P x y e t) (Q : Space P x y) :
    D - G.deg x - G.deg t ≤ (common Q t).card := by
  have u := card_le_card (subset_univ (P.missing x ∪ Q.val.missing t))
  rw [card_union,card_univ,Fintype.card_fin,
    missing_card_start h.frame.B.empty ((h.frame.deg x).le.trans (h.crit.cap x)),
    h.frame.deg,missing_card_other h.xt.symm h.ty,(h.sample Q).deg] at u
  have := h.low
  have := h.small
  unfold common
  omega

theorem seenA_card (h : AtT G P x y e t) (Q : Space P x y) :
    (seenA Q t).card = G.deg t := by
  rw [seenA,card_compl,Fintype.card_fin,missing_card_other h.xt.symm h.ty,(h.sample Q).deg]
  have := h.crit.cap t
  omega

omit [Fintype V] in
theorem outside_ne {c} (hb : b ∉ pal P x e) (hc : c ∈ P.missing x) :
    b ≠ c ∧ b ≠ e := by
  rw [pal, mem_insert,not_or] at hb
  exact ⟨fun eq => hb.2 (eq.symm ▸ hc),hb.1⟩

theorem AtT.not_e (h : AtT G P x y e t) {c} (hc : c ∈ P.missing x) : c ≠ e := by
  rintro rfl
  exact h.frame.B.block.disj h.frame.B.ne h.frame.B.empty (mem_missing.mp hc) h.my

end
end V6.LCount
