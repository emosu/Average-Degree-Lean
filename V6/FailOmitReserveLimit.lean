import V6.FailOmitReserve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The cutoff in the manuscript is the integer part of the logarithm.
It meets the concentration threshold eventually, and the normalized
error tends to zero for every fixed upper bound on the mean of J. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}
variable {r K : ℝ} {L : V → ℝ} {S : Space P x y → Finset V}

open Filter
open scoped Topology

def cutoff (D : ℕ) : ℝ := ⌊log D⌋₊

theorem cutoff_top : Tendsto cutoff atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp hn
  apply tendsto_atTop.2
  intro b
  filter_upwards [hl.eventually_ge_atTop (b+1)] with n h
  unfold cutoff
  linarith only [Nat.lt_floor_add_one (log n),h]

theorem cutoff_eventually :
    ∀ᶠ D : ℕ in atTop, 64 ≤ D ∧ 0 < cutoff D ∧
      2*cutoff D*((D:ℝ)^(2/3:ℝ)+2) ≤ D := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/3 by norm_num)).bound
    (show (0:ℝ)<1/4 by norm_num)
  have b := isLittleO_log_id_atTop.bound (show (0:ℝ)<1/8 by norm_num)
  filter_upwards [eventually_ge_atTop 64,cutoff_top.eventually_gt_atTop 0,
    hn.eventually a, hn.eventually b] with n hd hr h1 h2
  have dp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lp := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have le : cutoff n ≤ log n := Nat.floor_le lp
  have r0 := rpow_nonneg dp.le (1/3:ℝ)
  simp only [Real.norm_of_nonneg r0,Real.norm_of_nonneg lp] at h1
  simp only [id_eq,Real.norm_of_nonneg dp.le,Real.norm_of_nonneg lp] at h2
  have p := mul_le_mul_of_nonneg_right (le.trans h1) (rpow_nonneg dp.le (2/3:ℝ))
  rw [mul_assoc,← rpow_add dp,show (1/3:ℝ)+2/3=1 by norm_num,rpow_one] at p
  exact ⟨hd,hr,by linarith only [p,le,h2]⟩

theorem remainder_le (hd : 64 ≤ D) (hc : 1 ≤ cutoff D) :
    (2*cutoff D*((cutoff D)^2+4) + D*(cutoff D)^2*(768^24/(D:ℝ)^6))/D ≤
      (10+768^24)*((log D)^3/(D:ℝ)) := by
  have dp : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have le : cutoff D ≤ log D := Nat.floor_le (log_nonneg dp)
  have hl := hc.trans le
  have lp : 0 ≤ log D := zero_le_one.trans hl
  have cp := zero_le_one.trans hc
  have b : (cutoff D)^2 + 4 ≤ 5*(log D)^2 := by
    have p : (cutoff D)^2 ≤ (log D)^2 := pow_le_pow_left₀ cp le 2
    nlinarith only [p,hl]
  have c : (cutoff D)^2 ≤ (log D)^3 :=
    (pow_le_pow_left₀ cp le 2).trans (pow_le_pow_right₀ hl (by decide : 2 ≤ 3))
  have f : (D:ℝ)*(768^24/(D:ℝ)^6) ≤ 768^24 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [mul_comm (D:ℝ)]
    exact mul_le_mul_of_nonneg_left (by simpa using
      (pow_le_pow_right₀ dp (by decide : 1 ≤ 6))) (by positivity)
  rw [← mul_div_assoc (10+768^24:ℝ)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D)
  have a := mul_le_mul (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)) b
    (by positivity) (by positivity)
  have q := mul_le_mul f c (sq_nonneg _) (by positivity)
  linarith only [a,q]

theorem reserveRate_zero (K : ℝ) :
    Tendsto (fun D => reserveRate K (cutoff D) D) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => (log n)^3 / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_natCast,rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (↑(3:ℕ)) one_pos).tendsto_div_nhds_zero.comp hn
  have a : Tendsto (fun n => (K+1)/cutoff n) atTop (𝓝 0) := by
    simpa only [mul_zero,Pi.inv_apply,div_eq_mul_inv] using cutoff_top.inv_tendsto_atTop.const_mul (K+1)
  have b : Tendsto (fun D : ℕ =>
      (2*cutoff D*((cutoff D)^2+4) + D*(cutoff D)^2*(768^24/(D:ℝ)^6))/D) atTop (𝓝 0) := by
    have p := h3.const_mul ((10:ℝ)+768^24)
    rw [mul_zero] at p
    refine squeeze_zero' ?_ ?_ p
    · filter_upwards [cutoff_top.eventually_gt_atTop 0] with D h
      positivity
    filter_upwards [eventually_ge_atTop 64,cutoff_top.eventually_ge_atTop 1] with D h k
    exact remainder_le h k
  simpa only [add_zero] using a.add b

end
end V6.FailOmit
