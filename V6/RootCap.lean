import V6.RootScore
namespace V6.Uniform
noncomputable section

def pair (s w : ℝ) := max (1-(max (v w / v s-1) 0)^2) 0

theorem root_weights (m : ℕ) (s u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/36)
    (hs : 0 < s) (hs' : s ≤ 1-12*u) :
    0 ≤ lam m s ∧ lam m s ≤ 1 ∧ 0 < v s ∧ v s ≤ 11/12 ∧
    11*u ≤ cap s ∧ cap s ≤ 2/3 ∧ 4/11 ≤ v s*(1-5*u) := by
  unfold lam v cap hat
  have hl : 11*u ≤ 2/3 := by linarith
  by_cases h : s ≤ 4/9
  · simp only [if_pos h]
    rw [min_self]
    exact ⟨by norm_num, by norm_num, by norm_num,le_rfl,hl,le_rfl,by linarith⟩
  · simp only [if_neg h]
    refine ⟨?_,?_,div_pos (by norm_num) hs,(div_le_iff₀ hs).mpr (by linarith),
      le_min hl (by linarith),min_le_left _ _,?_⟩
    · split <;> norm_num
    · split <;> norm_num
    · rw [div_mul_eq_mul_div,le_div_iff₀ hs]
      linarith

private theorem narrow (s w u : ℝ) (hs : 1/2 < s) (hs' : s ≤ 1-12*u)
    (hu : 0 < u) (hu' : u ≤ 1/36) (hw : w ≤ 4/9) :
    (1-(max (v w / v s-1) 0)^2)*(β w-11*u) ≤ 1-2*s/3-11*u := by
  have hv : v w/v s = 121/48*s := by
    unfold v
    rw [if_pos hw,if_neg (by linarith : ¬s ≤ 4/9)]
    have hp : 0 < s := by linarith
    field_simp
    ring
  have hβ : 0 ≤ β w-11*u := by
    unfold β
    rw [sub_nonneg,le_min_iff]
    constructor <;> linarith
  rw [hv,max_eq_left (by linarith : 0 ≤ 121/48*s-1)]
  have hsq : 2*s-1 ≤ (121/48*s-1)^2 := by
    linarith only [sq_nonneg (121/48*s-1-48/121)]
  have hβ' : β w ≤ 2/3 := min_le_right _ _
  rcases le_total (1-(121/48*s-1)^2) 0 with hn|hn
  · exact (mul_nonpos_of_nonpos_of_nonneg hn hβ).trans (by linarith)
  · have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_right hβ' (11*u)) hn
    have h₂ := mul_le_mul_of_nonneg_left (by linarith : 1/3 ≤ 2/3-11*u)
      (sq_nonneg (121/48*s-1))
    linarith only [h₁,h₂,hsq]

private theorem wide (s w u : ℝ) (hs : 1/2 < s) (hs' : s ≤ 1-12*u)
    (hu : 0 < u) (hw : 4/9 < w) (hw' : w < s) :
    (1-(max (v w / v s-1) 0)^2)*(β w-11*u) ≤ 1-2*s/3-11*u := by
  have hp : 0 < s := by linarith
  have hwp : 0 < w := by linarith
  have hv : v w/v s = s/w := by
    unfold v
    rw [if_neg (not_le.mpr hw),if_neg (by linarith : ¬s ≤ 4/9)]
    field_simp
    ring
  rw [hv,max_eq_left (sub_nonneg.mpr ((one_le_div hwp).mpr hw'.le))]
  unfold β
  rw [min_eq_left (by linarith : 1-w ≤ 2/3)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hwp)
  have hi : (1-(s/w-1)^2)*(1-w-11*u)*w^2 = (2*s*w-s^2)*(1-w-11*u) := by
    field_simp
    ring_nf
    simp
  rw [hi]
  linarith only [mul_nonneg (by linarith : 0 ≤ 1-11*u-s) (sq_nonneg (s-w)),
    mul_nonneg hp.le (sq_nonneg (s-3/2*w)), mul_nonneg hp.le (sq_nonneg w)]

/-- The two-root cap in (eq:rootcap), divided by Δ, where u=1/Δ. -/
theorem root_cap (s w u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/36)
    (hs : 0 < s) (hs' : s ≤ 1-12*u) (hw : w ≤ 1-12*u) :
    pair s w * (β w - 11*u) ≤ cap s - 11*u := by
  have hβ : 0 ≤ β w - 11*u := by
    unfold β
    rw [sub_nonneg,le_min_iff]
    constructor <;> linarith
  have hc : 0 ≤ cap s - 11*u := sub_nonneg.mpr (root_weights 12 s u hu hu' hs hs').2.2.2.2.1
  have h₁ : pair s w ≤ 1 := by
    unfold pair
    rw [max_le_iff]
    exact ⟨by linarith [sq_nonneg (max (v w/v s-1) 0)],by norm_num⟩
  have h₂ := mul_le_of_le_one_left hβ h₁
  rcases le_or_gt s (1/2) with h|h
  · apply h₂.trans
    apply sub_le_sub_right
    unfold cap hat β
    apply le_min (min_le_right _ _)
    split
    · exact min_le_right _ _
    · exact (min_le_right _ _).trans (by linarith)
  have heq : cap s = 1-2*s/3 := by
    unfold cap hat
    rw [if_neg (by linarith : ¬s ≤ 4/9),min_eq_right (by linarith)]
  rw [heq] at hc ⊢
  rcases le_or_gt s w with hl|hl
  · exact h₂.trans (sub_le_sub_right ((min_le_left _ _).trans (by linarith)) _)
  unfold pair
  rw [max_mul_of_nonneg _ _ hβ,max_le_iff,zero_mul]
  refine ⟨?_,hc⟩
  rcases le_or_gt w (4/9) with h'|h'
  · exact narrow s w u h hs' hu hu' h'
  · exact wide s w u h hs' hu h' hl

end
end V6.Uniform
