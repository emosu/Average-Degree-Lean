import V6.EPBase
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Combine first and later losses in a single coloring. No product
of expectations is used, even when the number of destinations varies. -/
namespace V6.EP
open Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {k j o m : ℕ} {n : V → ℕ}

theorem p0_nonneg (o m : ℕ) : 0 ≤ p0 o m :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem p0_le (o m : ℕ) : p0 o m ≤ 1 := by
  by_cases z : o-1 = 0
  · simp [p0,z]
  have l : (0:ℝ) < ↑(o-1 : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
  exact (div_le_one l).mpr (Nat.cast_le.mpr (min_le_right _ _))

theorem p0_mul (o m : ℕ) : (↑(o-1 : ℕ) : ℝ) * p0 o m = ↑(min m (o-1) : ℕ) := by
  by_cases z : o-1 = 0
  · simp [z]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr z)

theorem p0_cap (o m : ℕ) : (↑(o-1 : ℕ) : ℝ) * p0 o m ≤ (m:ℝ) :=
  (p0_mul o m).le.trans (Nat.cast_le.mpr (min_le_left _ _))

theorem no_outside (ho : o ≤ 1) : raw k j o m n = 0 := by
  simp only [raw, Nat.sub_eq_zero_of_le ho, Nat.min_zero, zero_mul,add_zero]

theorem ep_formula (hn : ∑ t,n t ≤ k) (j : ℕ) (p : ℝ) :
    epcount k j n p = 1 + (((∑ t ∈ big k j n, (k-n t) : ℕ) : ℝ) -
      (1-p)*((∑ t ∈ big k j n, n t : ℕ) : ℝ)) / k := by
  unfold epcount
  simp only [Nat.cast_sum,mul_sum,← sum_sub_distrib]
  congr 2
  apply sum_congr rfl
  intro t _
  rw [Nat.cast_sub (n_le hn t)]
  ring

theorem raw_le (o m j : ℕ) (hk : 0 < k) (hn : ∑ t,n t ≤ k) :
    (raw k j o m n : ℝ)/k ≤ (↑(o-1 : ℕ) : ℝ)*epcount k j n (p0 o m) := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  rw [raw,ep_formula hn,div_le_iff₀ hk',mul_assoc,add_mul,div_mul_cancel₀ _ hk'.ne']
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hn]
  have s : (↑(∑ t ∈ big k j n, n t : ℕ) : ℝ) ≤ ↑(∑ t, n t : ℕ) :=
    Nat.cast_le.mpr (n_sum j k n)
  have l : (↑(min m (o-1) : ℕ) : ℝ) ≤ ↑(o-1 : ℕ) :=
    Nat.cast_le.mpr (min_le_right _ _)
  have a := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr s)
  have b := congrArg (fun z : ℝ => z * ↑(∑ t ∈ big k j n,n t : ℕ)) (p0_mul o m)
  dsimp only at b
  linarith only [a,b]

theorem epcount_le {p B : ℝ} {s : ℕ} (hs : (big k j n).card ≤ s) (hb : 0 ≤ B)
    (h : ∀ t ∈ big k j n, (k:ℝ)-(2-p)*(n t:ℝ) ≤ B) :
    epcount k j n p ≤ 1 + s*B/k := by
  have a := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at a
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (a.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hb)) (Nat.cast_nonneg _))

theorem ep_apply {d b : ℝ} (hk : 0 < k) (hn : ∑ t,n t ≤ k)
    (hb : 0 ≤ b) (h : epcount k j n (p0 o m) ≤ d + b*p0 o m) :
    (raw k j o m n : ℝ)/k ≤ (↑(o-1 : ℕ) : ℝ)*d + b*m := by
  have b' := mul_le_mul_of_nonneg_left (p0_cap o m) hb
  have bound := (raw_le o m j hk hn).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  linarith only [bound,b']

end
end V6.EP
