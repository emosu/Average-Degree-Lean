import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace V6

open Finset

variable {R : Type*}

private theorem orderedPair (u v a b : ℝ) (hu : 0 < u) (hv : 0 < v) (huv : u ≤ v)
    (ha : max (1 - (max (v / u - 1) 0)^2) 0 ≤ a)
    (hb : max (1 - (max (u / v - 1) 0)^2) 0 ≤ b) :
    2 * u * v ≤ u^2 * a + v^2 * b := by
  have h₁ := (le_max_left _ _).trans ha
  have h₂ := (le_max_left _ _).trans hb
  rw [max_eq_right (sub_nonpos.mpr ((div_le_one hv).mpr huv))] at h₂
  have hb' : 1 ≤ b := by simpa using h₂
  rw [max_eq_left (sub_nonneg.mpr ((one_le_div hu).mpr huv))] at h₁
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg u)
  have h₄ : u^2 * (1 - (v / u - 1)^2) = 2 * u * v - v^2 := by
    field_simp
    ring
  rw [h₄] at h₃
  linarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg v)]

/-- Symmetrization of the double sum. This part allows arbitrary real weights. -/
theorem sum_pair_bound (X : Finset R) (v H : R → ℝ) (a : R → R → ℝ)
    (hH : ∀ x ∈ X, 0 ≤ H x)
    (hpair : ∀ x ∈ X, ∀ t ∈ X, 2 * v x * v t ≤ v x ^ 2 * a x t + v t ^ 2 * a t x) :
    (∑ x ∈ X, v x * H x)^2 ≤ ∑ x ∈ X, v x ^ 2 * H x * ∑ t ∈ X, a x t * H t := by
  let F := fun x t => v x ^ 2 * H x * (a x t * H t)
  have h : (∑ x ∈ X, ∑ t ∈ X, 2 * (v x * H x * (v t * H t))) ≤
      ∑ x ∈ X, ∑ t ∈ X, (F x t + F t x) := by
    refine sum_le_sum fun x hx => sum_le_sum fun t ht => ?_
    dsimp [F]
    linarith only [mul_le_mul_of_nonneg_right (hpair x hx t ht) (mul_nonneg (hH x hx) (hH t ht))]
  have hs : (∑ x ∈ X, ∑ t ∈ X, F t x) = ∑ x ∈ X, ∑ t ∈ X, F x t := sum_comm
  simp only [sum_add_distrib, hs, ← mul_sum, ← sum_mul] at h
  dsimp [F] at h
  simp only [← mul_sum] at h
  linarith only [h]

/-- Lemma 2.4 of V6, at an arbitrary vertex. The values H x may be any
nonnegative reals. The upper bound 1 on a is unnecessary. -/
theorem mixed (X : Finset R) (v H : R → ℝ) (a : R → R → ℝ)
    (hv : ∀ x ∈ X, 0 < v x) (hH : ∀ x ∈ X, 0 ≤ H x)
    (ha : ∀ x ∈ X, ∀ t ∈ X, max (1 - (max (v t / v x - 1) 0)^2) 0 ≤ a x t) :
    (∑ x ∈ X, v x * H x)^2 ≤ ∑ x ∈ X, v x ^ 2 * H x * ∑ t ∈ X, a x t * H t := by
  apply sum_pair_bound X v H a hH
  intro x hx t ht
  rcases le_total (v x) (v t) with h | h
  · exact orderedPair _ _ _ _ (hv x hx) (hv t ht) h (ha x hx t ht) (ha t ht x hx)
  · linarith only [orderedPair _ _ _ _ (hv t ht) (hv x hx) h (ha t ht x hx) (ha x hx t ht)]

/-- The intermediate-vertex estimate (weightedM) in Section 2.2.
Tℓ bounds the sum of the nonnegative masses M. -/
theorem weightedM (X : Finset R) (μ M : R → ℝ) (Tℓ : ℝ)
    (hM : ∀ x ∈ X, 0 ≤ M x) (hmass : (∑ x ∈ X, M x) ≤ Tℓ) :
    (∑ x ∈ X, μ x * M x)^2 ≤ Tℓ * ∑ x ∈ X, μ x ^ 2 * M x := by
  have hpair : ∀ x ∈ X, ∀ t ∈ X, 2 * μ x * μ t ≤ μ x ^ 2 * 1 + μ t ^ 2 * 1 := by
    intro x _ t _
    linarith only [sq_nonneg (μ x - μ t)]
  have h := sum_pair_bound X μ M (fun _ _ => 1) hM hpair
  simp only [one_mul, ← sum_mul] at h
  rw [mul_comm Tℓ]
  exact h.trans (mul_le_mul_of_nonneg_left hmass
    (sum_nonneg fun x hx => mul_nonneg (sq_nonneg _) (hM x hx)))

end V6
