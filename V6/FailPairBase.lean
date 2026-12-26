import V6.Fixed

/-! Section 8, fixed deficiency. The three tests in Appendix B imply a
per-test estimate even with the correction at f = M − 1. -/
namespace V6.FailWalk
open Weights
open scoped Classical
noncomputable section

set_option maxHeartbeats 1800000
variable {M f r b ω a₁ a₂ : ℝ} {forced : Prop}

def linkWeight (M f : ℝ) := f*(f-1)/(M*(M-1))
def total (M f b ω : ℝ) := (1-ω)*(f/M)+(1+b)*linkWeight M f
def credit (M f b : ℝ) (forced : Prop) :=
  linkWeight M f + (if forced then 0 else b*linkWeight M f) -
    (if f+1 = M then 2/M else 0)

theorem b_nonneg (hm : 11 ≤ M) (test : PairTests M r b ω) : 0 ≤ b :=
  (div_nonneg (by norm_num) (by linarith : 0 ≤ M-2)).trans test.2.2.2.1

theorem r_le_b (hm : 11 ≤ M) (test : PairTests M r b ω) : r ≤ b := by
  simpa using (test.2.2.2.2.2.2 0 le_rfl (by linarith)).1

theorem link_top (hm : 11 ≤ M) : linkWeight M M = 1 := by
  unfold linkWeight
  exact div_self (mul_pos (by linarith) (by linarith)).ne'

theorem link_pred (hm : 11 ≤ M) : linkWeight M (M-1) = (M-2)/M := by
  have mp : 0 < M := by linarith
  have pp : 0 < M-1 := by linarith
  unfold linkWeight
  field_simp
  ring

theorem credit_ge_link (hm : 11 ≤ M) (test : PairTests M r b ω)
    (hf : f = 0 ∨ 1 ≤ f) (fr : forced → f = 0 ∨ f = M) :
    linkWeight M f ≤ credit M f b forced := by
  have mp : 0 < M := by linarith
  have b0 := b_nonneg hm test
  unfold credit
  by_cases p : f+1 = M
  · have nf : ¬ forced := by intro h; rcases fr h with h|h <;> linarith
    rw [if_neg nf,if_pos p,show f = M-1 from by linarith,link_pred hm]
    have b2 := (div_le_iff₀ (by linarith : 0 < M-2)).mp test.2.2.2.1
    linarith only [div_le_div_of_nonneg_right b2 mp.le, mul_div_assoc b (M-2) M]
  have link : 0 ≤ linkWeight M f := by
    rcases hf with rfl|hf
    · simp [linkWeight]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg mp.le (by linarith))
  rw [if_neg p,sub_zero]
  exact le_add_of_nonneg_right (by split; exact le_rfl; exact mul_nonneg b0 link)

/-- Remove the forced-label and penultimate corrections away from the
two exceptional values. At each exceptional value the credit alone pays r. -/
theorem fixed_scalar (hm : 11 ≤ M) (test : PairTests M r b ω)
    (hf : 0 ≤ f) (fr : forced → f = 0 ∨ f = M)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (h : r ≤ total M f b ω + a₁ + b*a₂) :
    r ≤ (1-ω)*(f/M)+a₁+b*a₂+credit M f b forced := by
  have rb := r_le_b hm test
  have hb := test.2.2.2.2.1
  have mp : 0 < M := by linarith
  have pos : 0 ≤ (1-ω)*(f/M)+a₁+b*a₂ :=
    add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr test.2.2.1)
      (div_nonneg hf mp.le)) ha₁) (mul_nonneg (b_nonneg hm test) ha₂)
  by_cases p : f+1 = M
  · have nf : ¬ forced := by intro h; rcases fr h with h|h <;> linarith
    refine rb.trans (le_trans ?_ (le_add_of_nonneg_left pos))
    unfold credit
    rw [if_neg nf,if_pos p,show f = M-1 from by linarith,link_pred hm]
    field_simp
    apply (le_div_iff₀ mp).mpr
    linarith
  by_cases eq : f = M
  · have lg := credit_ge_link hm test (Or.inr (by linarith)) fr
    rw [eq,link_top hm] at lg
    rw [eq] at pos ⊢
    exact rb.trans (hb.trans (lg.trans (le_add_of_nonneg_left pos)))
  unfold credit
  rw [if_neg p]
  unfold total at h
  split
  · rename_i ff
    have z := (fr ff).resolve_right eq
    simpa [z,linkWeight] using h
  linarith only [h]

end
end V6.FailWalk
