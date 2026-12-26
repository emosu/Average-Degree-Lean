import V6.JointDrop

namespace V6.Joint
theorem log_sq_cap {D : ℕ} (hd : 1 < D) : (Real.log D)^2 ≤ 2*(D:ℝ)/3 := by
  have hD : 1 < (D:ℝ) := by exact_mod_cast hd
  have hpos : 0 < (D:ℝ) := zero_lt_one.trans hD
  have hp := Real.exp_pos 1
  have he : (6:ℝ) ≤ (Real.exp 1)^2 := by
    have l := Real.add_one_le_exp (1/5)
    have s := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/5+1 by norm_num) l 5
    rw [← Real.exp_nat_mul] at s
    norm_num at s
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) s 2)
  have l := Real.log_le_sub_one_of_pos
    (div_pos (Real.sqrt_pos.mpr hpos) hp)
  rw [Real.log_div (Real.sqrt_pos.mpr hpos).ne' hp.ne',Real.log_sqrt hpos.le,Real.log_exp] at l
  have r : Real.log D / 2 ≤ Real.sqrt D / Real.exp 1 := by linarith only [l]
  have s := pow_le_pow_left₀ (div_nonneg (Real.log_pos hD).le (by norm_num)) r 2
  rw [div_pow,div_pow,Real.sq_sqrt hpos.le] at s
  have t := s.trans (div_le_div_of_nonneg_left hpos.le (by norm_num) he)
  linarith only [t]

end V6.Joint
