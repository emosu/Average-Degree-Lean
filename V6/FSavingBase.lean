import V6.DMixFee
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two quadratic bounds for first losses in Section 5.2. -/
namespace V6.DCount.Saving
open Finset
noncomputable section
set_option maxHeartbeats 1800000

def omega (k n : ℕ) : ℝ := (k:ℝ)*(k-1)/((n:ℝ)*(n-1))
def sigma (n : ℕ) : ℝ := ((n:ℝ)+2)^2/(8*((n:ℝ)-1)^2)
def f (D : ℕ) : ℝ := (1-2/(D:ℝ))*(1-3/(D:ℝ))
def pair (k a : ℕ) : ℝ := (a:ℝ)*(a-1)/((k:ℝ)*(k-1))
def loss (n a : ℕ) : ℝ := min 1 ((a:ℝ)/((n:ℝ)-1))

variable {D k n j a : ℕ}

theorem omega_pos (hk : 11 ≤ k) (hn : 11 ≤ n) : 0 < omega k n := by
  have h : (11:ℝ) ≤ k := by exact_mod_cast hk
  have g : (11:ℝ) ≤ n := by exact_mod_cast hn
  unfold omega
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

theorem pair_nonneg (hk : 11 ≤ k) (a : ℕ) : 0 ≤ pair k a := by
  have h : (11:ℝ) ≤ k := by exact_mod_cast hk
  by_cases ha : a = 0
  · simp [pair,ha]
  have A : (1:ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr A))
    (mul_nonneg (Nat.cast_nonneg _) (by linarith))

theorem omega_pair (hk : 11 ≤ k) (a n : ℕ) :
    omega k n*pair k a = (a:ℝ)*(a-1)/((n:ℝ)*(n-1)) := by
  have h : (11:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (k:ℝ)*(k-1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  unfold omega pair
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ hp]

theorem at_least_one (hk : 11 ≤ k) (hn : 11 ≤ n) (ha : n ≤ a) :
    1 ≤ omega k n*pair k a := by
  have h : (11:ℝ) ≤ n := by exact_mod_cast hn
  have l : (n:ℝ) ≤ a := by exact_mod_cast ha
  rw [omega_pair hk,le_div_iff₀ (mul_pos (by linarith : 0 < (n:ℝ)) (by linarith)),one_mul]
  exact mul_le_mul l (by linarith) (by linarith) (Nat.cast_nonneg _)

/-- This form of the inequality applies to every nonnegative real a,
including fractional multiplicities. -/
theorem first_quadratic (hn : 11 ≤ n) (a : ℝ) :
    a/((n:ℝ)-1) ≤ sigma n + 2*(a*(a-1)/((n:ℝ)*(n-1))) := by
  have h : (11:ℝ) ≤ n := by exact_mod_cast hn
  have x : (0:ℝ) < n := by linarith
  have y : 0 < (n:ℝ)-1 := by linarith
  rw [← sub_le_iff_le_add]
  have eq : a/((n:ℝ)-1) - 2*(a*(a-1)/((n:ℝ)*(n-1))) =
      a*((n:ℝ)+2-2*a)/((n:ℝ)*(n-1)) := by
    rw [show a/((n:ℝ)-1) = a*(n:ℝ)/((n:ℝ)*(n-1)) by
      rw [div_eq_div_iff y.ne' (mul_pos x y).ne']; ring,
      ← mul_div_assoc,← sub_div]
    exact congrArg (fun t : ℝ => t/((n:ℝ)*(n-1))) (by ring)
  rw [eq,sigma,div_le_div_iff₀ (mul_pos x y) (by positivity)]
  have z := mul_nonneg (sq_nonneg ((n:ℝ)+2-4*a)) (sq_nonneg ((n:ℝ)-1))
  have z' := mul_nonneg (sq_nonneg ((n:ℝ)+2)) y.le
  linarith only [z,z']

theorem ordinary (hk : 11 ≤ k) (hn : 11 ≤ n) (a : ℕ) :
    loss n a ≤ sigma n + 2*(omega k n*pair k a) := by
  rw [omega_pair hk]
  exact (min_le_right _ _).trans (first_quadratic hn a)

theorem small_term (hn : 17 ≤ n) (ha : a ≤ 2) : loss n a ≤ sigma n := by
  have h : (17:ℝ) ≤ n := by exact_mod_cast hn
  have y : 0 < (n:ℝ)-1 := by linarith
  have q : (a:ℝ) ≤ 2 := by exact_mod_cast ha
  refine (min_le_right _ _).trans ((div_le_div_of_nonneg_right q y.le).trans ?_)
  rw [sigma,div_le_div_iff₀ y (by positivity)]
  have z := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ (n:ℝ)-12 by linarith)
  have w := mul_nonneg z y.le
  linarith only [w,y]

theorem exceptional (hk : 11 ≤ k) (hn : 17 ≤ n) (ha : a ≤ 2 ∨ n ≤ a) :
    loss n a ≤ sigma n + omega k n*pair k a := by
  have p : 11 ≤ n := by omega
  rcases ha with a'|a'
  · exact (small_term hn a').trans
      (le_add_of_nonneg_right (mul_nonneg (omega_pos hk p).le (pair_nonneg hk a)))
  have s : 0 ≤ sigma n := by unfold sigma; positivity
  exact (min_le_left _ _).trans ((at_least_one hk p a').trans (le_add_of_nonneg_left s))

end
end V6.DCount.Saving
