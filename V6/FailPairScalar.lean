import V6.FailPairBase

/-! Scalar consequences of the compulsory, sparse-pair and short-list tests.
The final lemma treats the exceptional five-entry list separately. -/
namespace V6.FailWalk
open Weights
noncomputable section
set_option maxHeartbeats 1800000
variable {M f r b ω a₁ a₂ : ℝ}

theorem compulsory (hm : 11 ≤ M) (test : PairTests M r b ω)
    (hf : 0 ≤ f) (hfm : f ≤ M) (ha₁ : 0 ≤ a₁)
    (pay : 1-f/M ≤ a₁+a₂) :
    r ≤ total M f b ω + a₁ + b*a₂ := by
  refine (test.2.2.2.2.2.2 f hf hfm).1.trans ?_
  change total M f b ω + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left pay (b_nonneg hm test),
    mul_le_mul_of_nonneg_right test.2.2.2.2.1 ha₁]

theorem sparse (hm : 11 ≤ M) (test : PairTests M r b ω)
    (hf : 0 ≤ f) (hfm : f ≤ M) (ha₂ : 0 ≤ a₂)
    (pay : (M-2-f)*(M-3) ≤ 2*(M-3)+M*(M-1)*a₁) :
    r ≤ total M f b ω + a₁ + b*a₂ := by
  have mp : 0 < M := by linarith
  have pp : 0 < M-1 := by linarith
  have a : (M-3)*(M-4)/(M*(M-1)) + (2/(M-1)-1)*(f/M) ≤ a₁ := by
    rw [show (M-3)*(M-4)/(M*(M-1)) + (2/(M-1)-1)*(f/M) =
      ((M-3)*(M-4) + (3-M)*f)/(M*(M-1)) by field_simp; ring]
    exact (div_le_iff₀ (mul_pos mp pp)).mpr (by linarith only [pay])
  have h : r ≤ total M f b ω + (M-3)*(M-4)/(M*(M-1)) + (2/(M-1)-1)*(f/M) :=
    (test.2.2.2.2.2.2 f hf hfm).2.1
  linarith only [a,h,mul_nonneg (b_nonneg hm test) ha₂]

theorem short (hm : 11 ≤ M) (test : PairTests M r b ω)
    (hf : M-6 ≤ f) (hfm : f ≤ M) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    r ≤ total M f b ω + a₁ + b*a₂ := by
  have h : r ≤ total M f b ω := (test.2.2.2.2.2.2 f (by linarith) hfm).2.2 hf
  exact (h.trans (le_add_of_nonneg_right ha₁)).trans
    (le_add_of_nonneg_right (mul_nonneg (b_nonneg hm test) ha₂))

theorem five (hm : 11 ≤ M) (test : PairTests M r b ω)
    (hf : f = M-7) (ha₂ : 0 ≤ a₂)
    (pay : (M-2-f)*(M-3) ≤ 2*10+M*(M-1)*a₁) :
    r ≤ total M f b ω + a₁ + b*a₂ := by
  have mp : 0 < M := by linarith
  have pp : 0 < M-1 := by linarith
  have h : r ≤ total M (f+1) b ω :=
    (test.2.2.2.2.2.2 (f+1) (by linarith) (by linarith)).2.2 (by linarith)
  have charge : 5*f ≤ M*(M-1)*a₁ := by rw [hf] at pay ⊢; linarith only [pay]
  have step : (1-ω)*(M-1)+2*(1+b)*f ≤ 5*f := by
    linarith only [mul_le_mul_of_nonneg_left (show M-1 ≤ 3*f by linarith)
      (sub_nonneg.mpr test.2.2.1),
      mul_le_mul_of_nonneg_right test.2.2.2.2.2.1 (show 0 ≤ f by linarith)]
  refine (h.trans ?_).trans (le_add_of_nonneg_right (mul_nonneg (b_nonneg hm test) ha₂))
  rw [← sub_le_iff_le_add']
  rw [show total M (f+1) b ω - total M f b ω =
      ((1-ω)*(M-1)+2*(1+b)*f)/(M*(M-1)) by unfold total linkWeight; field_simp; ring]
  exact (div_le_iff₀ (mul_pos mp pp)).mpr (by linarith only [step,charge])

end
end V6.FailWalk
