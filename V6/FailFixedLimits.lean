import V6.FailBatchAbsorb
namespace V6.FailWalk.Batch
open Filter Real FailOmit
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

private theorem pow_log_zero (m : ℕ) :
    Tendsto (fun n : ℕ => (log n)^m/(n:ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,rpow_natCast,rpow_one] using
    (isLittleO_log_rpow_rpow_atTop (↑m) one_pos).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

theorem factor_zero (k : ℕ) : Tendsto (fun D => factor D k) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => (log n)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_log_atTop.comp hn)
  simpa only [factor,mul_zero,Pi.inv_apply,div_eq_mul_inv] using
    hl.inv_tendsto_atTop.const_mul (((3+k:ℕ):ℝ)+10)

theorem cover_zero (k : ℕ) : Tendsto (fun D => coverFee D k) atTop (𝓝 0) := by
  have h := ((pow_log_zero 2).const_mul (((((3+k:ℕ):ℝ)+6)*99)+8)).add
    ((pow_log_zero 4).const_mul 297)
  simp only [mul_zero,add_zero] at h
  refine h.congr fun n => ?_
  unfold coverFee FailSelect.smallPrice
  ring

theorem price_zero (k : ℕ) : Tendsto (fun D => priceError D k) atTop (𝓝 0) := by
  have a : Tendsto (fun n : ℕ => sqrt n / (n:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp hn
    refine h.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with n p
    change (n:ℝ)^(-(1/2:ℝ)) = _
    rw [show -(1/2:ℝ)=1/2-1 by norm_num,rpow_sub p,rpow_one,Real.sqrt_eq_rpow]
  have h := ((pow_log_zero 1).add (a.const_mul 13)).const_mul (k:ℝ)
  simp only [mul_zero,add_zero] at h
  refine h.congr fun n => ?_
  unfold priceError
  ring

theorem rest_zero (k : ℕ) : Tendsto (fun D => remainder D k 52) atTop (𝓝 0) := by
  have p := (tendsto_const_nhds (x:=(1:ℝ))).add (price_zero k)
  have q := (hn.inv_tendsto_atTop.const_mul ((k:ℝ)+1)).add (p.mul hn.inv_tendsto_atTop)
  have r := (q.add ((reserveRate_zero 52).const_mul 3)).add (rate_zero (3+k) 52)
  simpa only [remainder,div_eq_mul_inv,Pi.inv_apply,mul_zero,add_zero] using r

theorem error_zero (k : ℕ) :
    Tendsto (fun D : ℕ => error D k ⌊log D⌋₊) atTop (𝓝 0) := by
  have p := (((factor_zero k).const_mul 24).add (cover_zero k)).add (rest_zero k)
  have q := (p.add (price_zero k)).add (cutoff_top.inv_tendsto_atTop.const_mul 6)
  simpa only [error,cutoff,div_eq_mul_inv,Pi.inv_apply,mul_zero,add_zero] using q
end
end V6.FailWalk.Batch