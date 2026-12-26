import V6.MarkScores

namespace V6.Uniform
noncomputable section

def T₁ (n : ℕ) := (n-1)/(n-7)
def T₂ (n : ℕ) := ((2+T₁ n)*n)/(n-6)

theorem floors (n : ℕ) (hn : 17 ≤ n) : T₁ n = 1 ∧ T₂ n ≤ 4 := by
  have hp : 0 < n-7 := by omega
  have hq : 0 < n-6 := by omega
  have h : T₁ n = 1 := by
    unfold T₁
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hp]
      omega
    · rw [Nat.le_div_iff_mul_le hp]
      omega
  refine ⟨h,?_⟩
  unfold T₂
  rw [h]
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hq]
  omega

def JM (m : ℕ) (s t : ℝ) := markNum s t (T₂ m) / markDen s t
def L (s t : ℝ) :=
  let z := s/(1-2*s)
  3-z-2*z^3+1/16+9/8*(max (1-6*s) 0)^2+40*((1-s)*t)

set_option maxHeartbeats 2800000
/-- The comparison (eq:marktarget) with c₀=1/2 and the actual second floor.
The sign assumption on r(s-3u) holds for every integral degree at least 2. -/
theorem mark_target (m : ℕ) (s t : ℝ) (hm : 24 ≤ m) (hl : 0 < s)
    (hh : s ≤ 1/3) (ht : 0 < t) (hu : t ≤ 1/24)
    (hr : 0 ≤ (s-2*((1-s)*t))*(s-3*((1-s)*t))) :
    1-s ≤ 2*(1/2)*(29/10-(11/12)*JM m s t)-(1/2)^2*L s t := by
  have hcleared : 0 < markCleared s t (max (1-6*s) 0) := by
    rcases le_or_gt s (1/6) with h | h
    · rw [max_eq_left (by linarith : 0 ≤ 1-6*s)]
      exact lowerMark_0 s t hl h ht hu
    · rw [max_eq_right (by linarith : 1-6*s ≤ 0)]
      exact upperMark_0 s t h hh ht hu
  have h₁ : 0 < 1-2*s := by linarith
  have h₂ : 0 < 1-6*t := by linarith
  have h₃ : 0 < 1-3*t := by linarith
  have h₄ : 0 < 1-t := by linarith
  have h₅ : 0 < (1-s)*(1+t) := mul_pos (by linarith) (by linarith)
  have hp : 0 < markDen s t := by
    have hσ : 0 < markSigma t := by
      unfold markSigma
      linarith [sq_nonneg t]
    exact mul_pos (mul_pos (mul_pos h₂ h₃) h₅) hσ
  have hT : (T₂ m : ℝ) ≤ 4 := by exact_mod_cast (floors m (by omega)).2
  have hN : markNum s t (T₂ m) ≤ markNum s t 4 := by
    have h := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg h₂.le h₄.le) hr) h₅.le)
      ht.le) h₄.le) h₃.le) (sub_nonneg.mpr hT)
    unfold markNum
    dsimp only
    linarith only [h]
  have hdz : 0 < (1-2*s)^3 := pow_pos h₁ _
  have hx : (1-2*s)^3*(s/(1-2*s)) = s*(1-2*s)^2 := by field_simp; ring
  have hy : (1-2*s)^3*(s/(1-2*s))^3 = s^3 := by field_simp
  have hj : markDen s t * JM m s t = markNum s t (T₂ m) := by
    unfold JM
    exact mul_div_cancel₀ _ hp.ne'
  have hmain := mul_le_mul_of_nonneg_left hN hdz.le
  apply le_of_mul_le_mul_left _ hp
  apply le_of_mul_le_mul_left _ hdz
  unfold markCleared at hcleared
  unfold L
  dsimp only
  linarith only [hcleared,hmain,congrArg (fun z => markDen s t*z) hx,
    congrArg (fun z => markDen s t*z) hy, congrArg (fun z => (1-2*s)^3*z) hj]

end
end V6.Uniform
