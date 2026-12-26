import V6.LowTail
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity

/-! Conversion of the bounds for the totals of N, C+E and C+I into
the two normalized estimates. In the second conversion the coefficient
of the square-root error in the C+I bound is at most 500. -/
namespace V6.LowTail
noncomputable section
set_option maxHeartbeats 1700000

variable {r d D f : ℝ}

theorem degrees (hD : 0 < D) (hd : 2 ≤ d) (hs : r < 1/3)
    (he : r = d/D) (hf : f = D-d+1) :
    6 < D ∧ 2*d+1 ≤ f ∧ 0 < d ∧ 0 < f := by
  have z := (div_lt_iff₀ hD).mp (he ▸ hs : d/D < 1/3)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem prefactor (hd : 2 ≤ d) (hf : 2*d+1 ≤ f) :
    (1+1/d)*(1+(1/d)/2)*((d-2)*(f+1)) ≤ (1-3/d^2)*(d*f) := by
  have dp : 0 < d := by linarith
  have fp : 0 < f := by linarith
  have h₁ : (1+(1/d)/2)*(f+1) ≤ (1+1/d)*f := by
    apply le_of_mul_le_mul_right _ dp
    have z : 1/d*d = 1 := one_div_mul_cancel dp.ne'
    linarith only [hf,z,congrArg (fun x : ℝ => x*f) z]
  have h₂ : (1+1/d)^2*(d-2) ≤ (1-3/d^2)*d := by
    apply le_of_mul_le_mul_right _ (pow_pos dp 2)
    have z : 1/d*d = 1 := one_div_mul_cancel dp.ne'
    have u : 3/d^2*d^2 = 3 := div_mul_cancel₀ _ (pow_pos dp 2).ne'
    rw [show (1 + 1/d)^2 * (d-2)*d^2 = (d+1)^2*(d-2) by
      rw [mul_right_comm, ← mul_pow,add_mul,z,one_mul]]
    rw [mul_right_comm (1-3/d^2),sub_mul,u,one_mul]
    linarith
  have hv : 0 ≤ (1+1/d)*(d-2) := mul_nonneg (by positivity) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h₁ hv, mul_le_mul_of_nonneg_right h₂ fp.le]

theorem uniform_total (hD : 0 < D) (hd : 2 ≤ d) (hr : 0 < r) (hs : r < 1/3)
    (he : r = d/D) (hf : f = D-d+1) :
    g₀ r + (c*Q (a r)*(5*f) +
      c*P (a r)*(1+1/d)*(1+(1/d)/2)*((d-2)*(f+1)))/(d*f) ≤ L r D := by
  obtain ⟨_,h,dp,fp⟩ := degrees hD hd hs he hf
  obtain ⟨ap,aq⟩ := a_bounds hr hs
  have t : 0 ≤ 1-(a r)^2 := by nlinarith only [ap,aq]
  have w : 0 ≤ c*P (a r) := by
    unfold P c
    exact mul_nonneg (by norm_num) (mul_nonneg t (by linarith))
  refine le_trans ?_ (uniform_bound hr hs hd he)
  rw [add_assoc (g₀ r),add_le_add_iff_left,div_le_iff₀ (mul_pos dp fp)]
  have e : (5*c/d)*Q (a r)*(d*f) = c*Q (a r)*(5*f) := by
    field_simp
    ring
  linarith only [e,mul_le_mul_of_nonneg_left (prefactor hd h) w]

private theorem sqrt_error (hD : 6 < D) (hd : 2 ≤ d)
    (hf : 2*d+1 ≤ f) (fe : f = D-d+1) :
    (15+3*c)/D + c*(1+3/D)*(500/Real.sqrt f) + 24/D ≤ 1600/Real.sqrt D := by
  have dp : 0 < D := by linarith
  have fp : 0 < f := by linarith
  have sd := Real.sqrt_pos_of_pos dp
  have sf := Real.sqrt_pos_of_pos fp
  have hh : Real.sqrt D ≤ D := (Real.sqrt_le_iff).mpr
    ⟨dp.le,by linarith only [mul_nonneg dp.le (show 0 ≤ D-1 by linarith)]⟩
  have ht : Real.sqrt D ≤ 2*Real.sqrt f := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by linarith only [Real.sq_sqrt fp.le,hf,fe,hd]⟩
  have h₁ : 1/D ≤ 1/Real.sqrt D := div_le_div_of_nonneg_left zero_le_one sd hh
  have h₂ : 500/Real.sqrt f ≤ 1000/Real.sqrt D := by
    rw [div_le_div_iff₀ sf sd]
    linarith
  have h₃ : 1+3/D ≤ 3/2 := by
    have q : 3/D ≤ 1/2 := (div_le_iff₀ dp).mpr (by linarith)
    linarith
  have h₄ := mul_le_mul h₃ h₂ (by positivity) (by norm_num)
  have h₅ := div_pos zero_lt_one sd
  unfold c
  simp only [div_eq_mul_inv] at h₁ h₄ h₅ ⊢
  linarith only [h₁,h₄,h₅]

theorem large_total (hD : 0 < D) (hd : 2 ≤ d) (hr : 0 < r) (hs : r < 1/3)
    (he : r = d/D) (hf : f = D-d+1) :
    g₀ r + ((1+3*r)*(5*f)+c*(1+3/D)*((d-2)*f+500*(d-2)*Real.sqrt f))/(d*f) ≤
      Lstar r + 1600/Real.sqrt D := by
  obtain ⟨hD',h,dp,fp⟩ := degrees hD hd hs he hf
  have sf := Real.sqrt_pos_of_pos fp
  have cp : 0 < c := by unfold c; norm_num
  have walk : ((1+3*r)*(5*f))/(d*f) = 5/d + 15/D := by
    rw [he]
    field_simp
    ring
  have base : c*((d-2)*f)/(d*f) = c - 2*c/d := by
    field_simp
    ring
  have extra : c*(3/D)*((d-2)*f)/(d*f) ≤ 3*c/D := by
    have v := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show d-2 ≤ d by linarith) fp.le)
      (show 0 ≤ c*(3/D) by positivity)
    rw [div_le_iff₀ (mul_pos dp fp)]
    exact le_trans v (le_of_eq (by ring))
  have err : c*(1+3/D)*(500*(d-2)*Real.sqrt f)/(d*f) ≤
      c*(1+3/D)*(500/Real.sqrt f) := by
    have ht : 500*(d-2)*Real.sqrt f ≤ 500/Real.sqrt f*(d*f) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ sf]
      rw [mul_assoc _ (Real.sqrt f),← sq,Real.sq_sqrt fp.le]
      linarith only [fp]
    rw [div_le_iff₀ (mul_pos dp fp),mul_assoc (c*(1+3/D))]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have agg := sqrt_error hD' hd h hf
  have near := large_bound hr hs hd he
  simp only [div_eq_mul_inv] at base walk extra err agg near ⊢
  linarith only [base,walk,extra,err,agg,near]

end
end V6.LowTail
