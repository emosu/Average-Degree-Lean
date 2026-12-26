import V6.LowCoefBase

/-! Add the four path types using the three inequalities from counting
inverse images. The factor fτ is written U + τ throughout. -/
namespace V6.LowCoef
noncomputable section
set_option maxHeartbeats 2200000
variable {r v D N A B M C E I J S : ℝ}

theorem Range.v_two (h : Range r v) : V r v ≤ 2 := by
  have z : r / hh r v ≤ 1 := (div_le_one h.hpos).mpr (by unfold hh; linarith [h.rs,h.vs])
  unfold V
  linarith

theorem Range.v_small (h : Range r v) : V r v ≤ 1+3*r := by
  unfold V
  apply add_le_add_left
  rw [div_le_iff₀ h.hpos]
  have gap : 1/3 ≤ hh r v := by unfold hh; linarith [h.rs,h.vs]
  nlinarith only [mul_le_mul_of_nonneg_left gap h.rp.le]

theorem Range.tau_small (h : Range r v) (hd : 0 < D) : tau D r v ≤ 3/D := by
  unfold tau
  rw [div_le_div_iff₀ (mul_pos hd h.hpos) hd]
  have gap : 1/3 ≤ hh r v := by unfold hh; linarith [h.rs,h.vs]
  nlinarith only [mul_le_mul_of_nonneg_left gap hd.le]

theorem Range.w_eq (h : Range r v) (hd : 0 < D) : W D r v = V r v-1-2*tau D r v := by
  unfold W V tau
  have hh' := h.hpos
  field_simp
  ring

theorem Range.hw (h : Range r v) (hd : 0 < D) :
    (1+tau D r v)*W D r v ≤ V r v-1 := by
  rw [h.w_eq hd]
  have b := (h.taupos hd).le
  nlinarith only [mul_le_mul_of_nonneg_right h.v_two b,b,sq_nonneg (tau D r v)]

theorem Range.UV_eq (h : Range r v) :
    U r v + v/hh r v*V r v = U r v*V r v+eps r v := by
  rw [h.eps_eq]
  unfold U
  ring

theorem Range.VA (h : Range r v) : V r v-1 = a r*(1+eps r v) := by
  unfold V a eps
  have hh' := h.hpos
  have hr := h.two
  field_simp
  unfold hh
  ring

theorem Range.UA (h : Range r v) : U r v = (1+a r)*(1+eps r v) := by
  linarith only [h.VA,h.eps_eq]

theorem Range.Ftau (h : Range r v) (hd : 0 < D) :
    (D-D*r+1)*tau D r v = U r v + tau D r v := by
  unfold tau U
  have hh' := h.hpos
  field_simp
  unfold hh
  ring

theorem low_sum (h : Range r v) (hd : 0 < D) (n : 0 ≤ N) (_b : 0 ≤ B) (k : 0 ≤ C)
    (ten : A+M ≤ W D r v*(N+B)+(U r v+tau D r v)*C)
    (one : (1+W D r v)*B ≤ (1+tau D r v)*V r v*J)
    (j : J ≤ U r v*I + W D r v*N + (v/hh r v)*C) :
    N+A+B+M ≤ V r v ^ 2*N + (1+tau D r v)*(U r v*V r v*I + (U r v*V r v+eps r v)*C) := by
  have t := (h.taupos hd).le
  have vp := h.vpos
  have j' := mul_le_mul_of_nonneg_left j (show 0 ≤ (1+tau D r v)*V r v by positivity)
  have oneW : 1 + W D r v ≤ V r v := by rw [h.w_eq hd]; linarith
  have n₁ := mul_le_mul_of_nonneg_right oneW n
  have n₂ := mul_le_mul_of_nonneg_right (h.hw hd) (mul_nonneg vp.le n)
  have c₁ := mul_le_mul_of_nonneg_right h.U1 (mul_nonneg t k)
  have c₂ := congrArg (fun w : ℝ => w * ((1+tau D r v)*C)) h.UV_eq
  dsimp at c₂
  linarith only [ten,one,j',n₁,n₂,c₁,c₂]

end
end V6.LowCoef
