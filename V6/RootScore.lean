import V6.ScoreLow
import V6.ScoreMid
import V6.ScoreHigh
import V6.ScoreEarly
import V6.Affine
import V6.MarkRows

namespace V6.Uniform
noncomputable section
set_option maxHeartbeats 1800000

def ν (m : ℕ) : ℝ := ↑((m+1)/(m-8) : ℕ)
def dk (m : ℕ) (t : ℝ) := ν m * max (17*t-1) 0
def θ (m : ℕ) (t : ℝ) := ν m * min (9*t) (1-8*t)
def β (s : ℝ) := min (1-s) (2/3)
def hat (s : ℝ) := if s ≤ 4/9 then 2/3 else 1-2*s/3
def cap (s : ℝ) := min (2/3) (hat s)
def lam (m : ℕ) (s : ℝ) : ℝ :=
  if s ≤ 4/9 then 3/5 else if 18 ≤ m then 1 else 5/6
def v (s : ℝ) : ℝ := if s ≤ 4/9 then 11/12 else (4/11)/s
def vD (s : ℝ) : ℝ := if s ≤ 4/9 then 1 else s
def vN (s : ℝ) : ℝ := if s ≤ 4/9 then 11/12 else 4/11
def sv (s : ℝ) : ℝ := if s ≤ 4/9 then s*(11/12) else 4/11
def W (m : ℕ) := max (29/10-(2/11)*(m:ℝ)) 0
def h (s t : ℝ) := if s ≤ 1/3 then 2/3-11*((1-s)*t) else 1-11*t
def z (s : ℝ) := if s ≤ 1/3 then (1-3*s)*(2/3-s) else 0
def b (s t : ℝ) := if s ≤ 1/3 then (1-s)*t else t
def early (m : ℕ) : Bool := decide (m ≤ 17)
def Ttop (m : ℕ) : ℝ := if m ≤ 17 then (T₂ (m-1) : ℝ) else 4

def score (m : ℕ) (s t q : ℝ) :=
  cleared (early m) s t q (β s) (hat s) (lam m s) (ν m) (dk m t) (θ m t)
    (T₁ (m-1)) (Ttop m) (W m) (vD s) (vN s) (sv s) (h s t) (z s) (b s t)

private theorem high_ν (m : ℕ) (hm : 18 ≤ m) : ν m = 1 := by
  have hp : 0 < m-8 := by omega
  have h₁ : (m+1)/(m-8) = 1 := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hp]
      omega
    · rw [Nat.le_div_iff_mul_le hp]
      omega
  unfold ν
  rw [h₁,Nat.cast_one]

private theorem large_rows (m : ℕ) (s t q : ℝ) (hm : 18 ≤ m) (hs : 0 < s) (hs' : s ≤ 1)
    (ht : 0 < t) (hu : t ≤ 1/18) (hq : q = 0 ∨ q = s) : 0 < score m s t q := by
  have hν := high_ν m hm
  have hm' : (18:ℝ) ≤ m := by exact_mod_cast hm
  have hdk : dk m t = 0 := by
    unfold dk
    rw [max_eq_right (by linarith : 17*t-1 ≤ 0),mul_zero]
  have hθ : θ m t = 9*t := by
    unfold θ
    rw [hν,one_mul,min_eq_left (by linarith : 9*t ≤ 1-8*t)]
  have hW : W m = 0 := max_eq_right (by linarith)
  have he : early m = false := by simp [early, show ¬m ≤ 17 by omega]
  have hT : Ttop m = 4 := by simp [Ttop, show ¬m ≤ 17 by omega]
  unfold score
  rw [hν,hdk,hθ,hW,he,hT,(floors (m-1) (by omega)).1,Nat.cast_one]
  rcases le_or_gt s (1/3) with hl | hl
  · have hh : s ≤ 4/9 := by linarith
    simp only [β,hat,lam,vN,vD,sv,h,z,b,if_pos hh,if_pos hl,
      min_eq_right (by linarith : 2/3 ≤ 1-s)]
    rcases hq with hq|hq <;> subst q
    · exact low_0 s t hs hl ht hu
    · exact low_1 s t hs hl ht hu
  · rcases le_or_gt s (4/9) with hh | hh
    · simp only [β,hat,lam,vN,vD,sv,h,z,b,if_pos hh,if_neg (not_le.mpr hl),
        min_eq_left (by linarith : 1-s ≤ 2/3)]
      rcases hq with hq|hq <;> subst q
      · exact mid_0 s t hl hh ht hu
      · exact mid_1 s t hl hh ht hu
    · simp only [β,hat,lam,vN,vD,sv,h,z,b,if_neg (not_le.mpr hh),if_neg (not_le.mpr hl),
        if_pos hm,min_eq_left (by linarith : 1-s ≤ 2/3)]
      rcases hq with hq|hq <;> subst q
      · exact high_0 s t hh hs' ht hu
      · exact high_1 s t hh hs' ht hu

private theorem early_rows (m : ℕ) (s q : ℝ) (hm : 12 ≤ m) (hm' : m ≤ 17)
    (hs : 1-(m:ℝ)/36 ≤ s) (hh : s < 1) (hq : q = 0 ∨ q = s) :
    0 < score m s (1/(m:ℝ)) q := by
  have h₁ : (m:ℝ) ≤ 17 := by exact_mod_cast hm'
  have h₂ : ¬s ≤ 4/9 := by linarith
  have h₃ : ¬s ≤ 1/3 := by linarith
  have hν : ν m = if m = 12 then 3 else 2 := by interval_cases m <;> norm_num [ν]
  have hT : (T₁ (m-1) : ℝ) = if m ≤ 14 then 2 else 1 := by
    interval_cases m <;> norm_num [T₁]
  have hU : Ttop m = if m ≤ 13 then 8 else if m = 14 then 7 else if m ≤ 16 then 5 else 4 := by
    interval_cases m <;> norm_num [Ttop,T₂,T₁]
  have hEq : score m s (1/(m:ℝ)) q = earlyScore m s q := by
    simp only [score,dk,θ,β,hat,lam,vN,vD,sv,h,z,b,W,early,earlyScore,hν,hT,hU,if_neg h₂,if_neg h₃,
      if_neg (show ¬18 ≤ m by omega),decide_eq_true hm', min_eq_left (by linarith : 1-s ≤ 2/3)]
  rw [hEq]
  interval_cases m <;> rcases hq with hq|hq <;> subst q
  · exact early12_0 s (by norm_num at hs; linarith) hh
  · exact early12_1 s (by norm_num at hs; linarith) hh
  · exact early13_0 s (by norm_num at hs; linarith) hh
  · exact early13_1 s (by norm_num at hs; linarith) hh
  · exact early14_0 s (by norm_num at hs; linarith) hh
  · exact early14_1 s (by norm_num at hs; linarith) hh
  · exact early15_0 s (by norm_num at hs; linarith) hh
  · exact early15_1 s (by norm_num at hs; linarith) hh
  · exact early16_0 s (by norm_num at hs; linarith) hh
  · exact early16_1 s (by norm_num at hs; linarith) hh
  · exact early17_0 s (by norm_num at hs; linarith) hh
  · exact early17_1 s (by norm_num at hs; linarith) hh

theorem score_pos (m : ℕ) (s q : ℝ) (hm : 12 ≤ m) (hs : 0 < s) (hs' : s < 1)
    (hs₀ : 1-(m:ℝ)/36 ≤ s) (hq : 0 ≤ q) (hq' : q ≤ s) :
    0 < score m s (1/(m:ℝ)) q := by
  have he (r : ℝ) (hr : r = 0 ∨ r = s) : 0 < score m s (1/(m:ℝ)) r := by
    by_cases hm' : m ≤ 17
    · exact early_rows m s r hm hm' hs₀ hs' hr
    · have hp : (18:ℝ) ≤ m := by exact_mod_cast (show 18 ≤ m by omega)
      exact large_rows m s _ r (by omega) hs hs'.le (one_div_pos.mpr (by linarith))
        ((div_le_iff₀ (by linarith : (0:ℝ) < m)).mpr (by linarith)) hr
  have hA : Aff (score m s (1/(m:ℝ))) := by unfold score; apply score_affine
  exact hA.interval hq hq' (he 0 (.inl rfl)) (he s (.inr rfl))

end
end V6.Uniform
