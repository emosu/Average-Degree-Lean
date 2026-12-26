import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
The two limits used after the explicit estimates of Lemma 6.2. Both
variables range over natural numbers. The constant k in the first limit
is held fixed.
-/
namespace V6.Color
open Filter Real
open scoped Topology

theorem forced_fixed_limit (k : ℕ) :
    Tendsto (fun Δ : ℕ => (k : ℝ) * (log Δ + 13 * √(Δ : ℝ)) / Δ)
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop := by
    simp_rw [sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hn
  have hr : Tendsto (fun n : ℕ => √(n : ℝ) / n) atTop (𝓝 0) := by
    simp_rw [sqrt_div_self]
    exact hs.inv_tendsto_atTop
  simpa only [mul_zero,add_zero,mul_div_assoc,add_div] using
    ((hl.add (hr.const_mul 13)).const_mul (k : ℝ))

theorem forced_unbounded_limit :
    Tendsto (fun k : ℕ => (2 : ℝ) / k) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa only [mul_zero,div_eq_mul_inv] using hn.inv_tendsto_atTop.const_mul (2 : ℝ)

end V6.Color
