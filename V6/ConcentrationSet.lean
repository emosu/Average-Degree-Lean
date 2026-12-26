import V6.Sweep
import V6.FanDegree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace V6.Color
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {Δ : ℕ} {P : Color V Δ} {x y : V}

def missesOn (P : Color V Δ) (S : Finset V) (i : Fin Δ) : ℝ :=
  ((S.filter fun t => P.miss t i).card : ℝ)

def allNbr (P : Color V Δ) (x y w : V) : Finset V :=
  univ.filter fun t => P.aug x y w t ∧ t ≠ x ∧ t ≠ y

def smallNbr (P : Color V Δ) (x y w : V) : Finset V :=
  (P.allNbr x y w).filter fun t => ((Δ - P.deg x y t : ℕ) : ℝ) ≤ (Real.log Δ)^2

theorem allNbr_card (_h : Blank P x y) (w : V) : (P.allNbr x y w).card ≤ Δ := by
  have e (t) (ht : t ∈ P.allNbr x y w) : ∃ i, P.edge w t i := by
    obtain ⟨ha,hx,hy⟩ := (mem_filter.mp ht).2
    rcases ha with h|h|h
    · exact h
    · exact (hy h.2).elim
    · exact (hx h.1).elim
  refine le_trans ?_ (Fintype.card_fin Δ).le
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun t : ↥(P.allNbr x y w) => (e t t.property).choose)
  · rintro ⟨t,ht⟩ ⟨u,hu⟩ a
    apply Subtype.ext
    change (e t ht).choose = (e u hu).choose at a
    have he := (e t ht).choose_spec
    rw [a] at he
    exact P.det he (e u hu).choose_spec

theorem smallNbr_card (h : Blank P x y) (w : V) : (P.smallNbr x y w).card ≤ Δ :=
  (card_le_card (filter_subset _ _)).trans (allNbr_card h w)

theorem smallNbr_sum (h : Blank P x y) (w : V) (Q : Space P x y) :
    (∑ i, Q.val.missesOn (P.smallNbr x y w) i) ≤ (Δ : ℝ)*(Real.log Δ)^2 := by
  let S := P.smallNbr x y w
  have pairCount : (∑ i, Q.val.missesOn S i) = ∑ t ∈ S, ((Q.val.missing t).card : ℝ) := by
    have count {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
        ((s.filter p).card : ℝ) = ∑ a ∈ s, if p a then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp only [missesOn, missing, count]
    exact sum_comm
  rw [pairCount]
  calc
    _ ≤ ∑ _t ∈ S, (Real.log Δ)^2 := by
      apply sum_le_sum
      intro t ht
      obtain ⟨ha, hb⟩ := mem_filter.mp ht
      obtain ⟨_,hx,hy⟩ := (mem_filter.mp ha).2
      have eq : Q.val.deg x y t = P.deg x y t := by
        have he : Q.val.aug x y t = P.aug x y t := by
          funext u
          simp [aug, Q.property.1]
        rw [deg, deg, he]
      rw [missing_card_other hx hy, eq]
      exact hb
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (smallNbr_card h w)) (sq_nonneg _)
end
end V6.Color
