import V6.Tail

/-! The low-degree comparison including the cost of marks in Appendix B.2. -/
namespace V6.Weights
noncomputable section
set_option maxHeartbeats 1600000

def J₀ (s : ℝ) := 8/3*s + 11/6*s^2
def Lstar (s : ℝ) := 2*(1-s) + 3/2*max (1-6*s) 0
def Z₀ (s : ℝ) := 4*(3/8)*(1-J₀ s) - (3/8)^2*Lstar s

private theorem c_low (s : ℝ) (hs : 0 ≤ s) (hh : s ≤ 1/3) : c s ≤ 1/8 := by
  unfold c
  rw [div_le_iff₀ (by linarith : 0 < 11+3*s)]
  linarith

private theorem bv_two : bv 2 = 1 := by unfold bv; norm_num

theorem low_weights (s : ℝ) (hs : 0 ≤ s) (hh : s ≤ 1/3) :
    Admissible s (2/3) 2 (1/8) (2/3) := by
  unfold Admissible vf
  rw [bv_two]
  have h := mul_le_mul_of_nonneg_left (c_low s hs hh) hs
  norm_num
  linarith

private theorem low_A (s q : ℝ) (hs : 0 ≤ s) (hh : s ≤ 1/3) (hq : 0 ≤ q) (hq' : q ≤ s) :
    A s (2/3) 2 (1/8) (2/3) q ≤ 4 ∧
    47/10*s - 149/12*s^2 + (1-13/2*s+7*s^2)*q ≤ A s (2/3) 2 (1/8) (2/3) q - 3*s := by
  have hk : 4/9 ≤ K (2/3) (1/8) q ∧ K (2/3) (1/8) q ≤ 9/20 := by
    unfold K
    constructor <;> linarith
  have hg : g (2/3) (1/8) q ≤ 1/2 := by
    unfold g
    rw [max_le_iff, max_le_iff]
    obtain ⟨hl,hu⟩ := hk
    exact ⟨by linarith, by linarith, by linarith⟩
  have hcost : q*g (2/3) (1/8) q + 2*(1/20)*(2/3) ≤ 2*K (2/3) (1/8) q/3 := by
    linarith [hk.1, mul_le_mul_of_nonneg_left hg hq]
  unfold A Φ
  rw [max_eq_left hcost, bv_two]
  have hz : 0 ≤ 1-q := by linarith
  have hv := mul_nonneg (sq_nonneg s) hz
  constructor
  · have hz₁ := mul_nonneg hv (c_bounds s hs).1
    have hz₂ := mul_nonneg hs (sub_nonneg.mpr hq')
    have hz₃ := mul_nonneg hq hs
    have hz₄ := mul_nonneg hq hz
    have hz₅ := mul_nonneg (by linarith [hk.1] : 0 ≤ K (2/3) (1/8) q) (add_nonneg hq hs)
    linarith only [hh, hq', hz₁,hz₂,hz₃,hz₄,hz₅,hv,sq_nonneg s]
  · have hz₁ := mul_le_mul_of_nonneg_left (c_low s hs hh) hv
    have hz₂ := mul_le_mul_of_nonneg_left hk.2 (add_nonneg hq hs)
    linarith only [hz₁,hz₂,sq_nonneg (q-s),mul_nonneg (sq_nonneg s) hq,hq]

theorem low_gain (s q : ℝ) (hs : 0 ≤ s) (hh : s ≤ 1/3) (hq : 0 ≤ q) (hq' : q ≤ s) :
    A s (2/3) 2 (1/8) (2/3) q ≤ 4 ∧
    (1-3*s)*(1-Z₀ s) ≤ 2/3*(A s (2/3) 2 (1/8) (2/3) q - 3*s) := by
  obtain ⟨ha,hb⟩ := low_A s q hs hh hq hq'
  refine ⟨ha, ?_⟩
  have h₀ : 0 ≤ 1-3*s := by linarith
  have hz : 5-29/2*s ≤ 47/10-149/12*s + (1-13/2*s+7*s^2) := by
    linarith only [sq_nonneg (s-53/168)]
  have hz₁ := mul_le_mul_of_nonneg_left hz hq
  rcases le_total s (1/6) with h | h
  · have hz₂ := mul_le_mul_of_nonneg_left
      (show 9/2*(1-3*s) ≤ 47/10-149/12*s by linarith) (sub_nonneg.mpr hq')
    have hz₃ := mul_le_mul_of_nonneg_left
      (show 9/2*(1-3*s) ≤ 5-29/2*s by linarith) hq
    have hl : 1-Z₀ s ≤ 3*s := by
      unfold Z₀ J₀ Lstar
      rw [max_eq_left (by linarith : 0 ≤ 1-6*s)]
      linarith only [h, hs, mul_nonneg hs (sub_nonneg.mpr h)]
    linarith only [hz₁,hz₂,hz₃,hb,mul_le_mul_of_nonneg_left hl h₀]
  · have hz₂ := mul_le_mul_of_nonneg_left
      (show 5-29/2*s ≤ 47/10-149/12*s by linarith) (sub_nonneg.mpr hq')
    have hl : 1-Z₀ s ≤ 5*s-1/3 := by
      unfold Z₀ J₀ Lstar
      rw [max_eq_right (by linarith : 1-6*s ≤ 0)]
      linarith only [h, hh, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hh)]
    linarith only [hz₁,hz₂,hb,mul_le_mul_of_nonneg_left hl h₀,sq_nonneg (1-4*s)]

end
end V6.Weights
