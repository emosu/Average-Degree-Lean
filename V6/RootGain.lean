import V6.RootScore

namespace V6.Uniform
noncomputable section
set_option maxHeartbeats 2800000

def D (m : ℕ) (s t q : ℝ) :=
  destN s t q (β s) (lam m s) (ν m) (dk m t) (θ m t) / d t

def X (m : ℕ) (s t q α T : ℝ) :=
  numX (early m) s t q (β s) α (T₁ (m-1)) T / (d t * denN (early m) t)

def P (m : ℕ) (s t q : ℝ) :=
  4*(11/40)*lam m s*((7/4)*q-(11/40)*D m s t q)
def Q (m : ℕ) (s t q α T : ℝ) :=
  s*v s*(2*((29/10)*(1-q)-(2/11)*(s-q-(1-s)*t)) - v s*X m s t q α T)

theorem d_pos (t : ℝ) (ht : t ≤ 1/12) : 0 < d t := by unfold d; linarith

theorem den_pos (e : Bool) (t : ℝ) (ht : t ≤ 1/12) : 0 < denN e t := by
  unfold denN
  split
  · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith [sq_nonneg t])

private theorem N_mono (m : ℕ) (s t q : ℝ) (_hm : 12 ≤ m)
    (hs : s ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/12) (hq : q ≤ s)
    (hr : 0 ≤ (s-2*((1-s)*t))*(s-3*((1-s)*t))) :
    numN (early m) s t q (T₁ (m-1)) (T₂ (m-1)) ≤
    numN (early m) s t q (T₁ (m-1)) (Ttop m) := by
  unfold Ttop
  split
  · exact le_rfl
  · next h =>
    have he : early m = false := by simp [early,h]
    have hT : (T₂ (m-1):ℝ) ≤ 4 := by exact_mod_cast (floors (m-1) (by omega)).2
    have hprod := mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg hr ht.le) (sub_nonneg.mpr hT))
      (by linarith : 0 ≤ 1-q)) (by linarith : 0 ≤ 1-4*t)) (sq_nonneg (1-2*t))
    rw [he]
    simp only [numN,fN,Bool.false_eq_true,if_false]
    linarith only [hprod]

private theorem X_mono (m : ℕ) (s t q : ℝ) (hm : 12 ≤ m)
    (hs₀ : 0 ≤ s) (hs : s ≤ 1) (ht : 0 < t) (ht' : t ≤ 1/12) (hq : q ≤ s-(1-s)*t)
    (hr : 0 ≤ (s-2*((1-s)*t))*(s-3*((1-s)*t))) :
    X m s t q (cap s) (T₂ (m-1)) ≤ X m s t q (hat s) (Ttop m) := by
  have h₁ : 0 ≤ (1-s)*t := mul_nonneg (sub_nonneg.mpr hs) ht.le
  have h₂ : (1-s)*t ≤ 1/12 := by
    linarith [mul_nonneg hs₀ ht.le]
  have hd := d_pos t ht'
  have hn := den_pos (early m) t ht'
  have hq' : q ≤ s := by linarith
  have hA : exclN s t (β s) (cap s) ≤ exclN s t (β s) (hat s) := by
    have hα : cap s ≤ hat s := min_le_right _ _
    have hk := mul_nonneg (sub_nonneg.mpr hα) (by linarith : 0 ≤ 1+s-(1-s)*t)
    unfold exclN
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hd.le
    linarith only [hk]
  unfold X
  apply div_le_div_of_nonneg_right _ (mul_pos hd hn).le
  unfold numX
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hn.le
    apply add_le_add (mul_le_mul_of_nonneg_right hA (by linarith))
    apply mul_le_mul_of_nonneg_left _ hd.le
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_right (by linarith [show cap s ≤ hat s from min_le_right _ _])
      (by linarith)
  · exact mul_le_mul_of_nonneg_left (N_mono m s t q hm hs ht ht' hq' hr) hd.le

theorem scale_score (m : ℕ) (s t q : ℝ) (hs : 0 < s) (ht : t ≤ 1/12) :
    score m s t q =
    vD s * d t * denN (early m) t *
      (h s t*(P m s t q + Q m s t q (hat s) (Ttop m) - 1) +
        (z s + b s t*M s t (W m))) := by
  have h₁ : vD s * v s = vN s := by
    unfold vD v vN
    split
    · ring
    · field_simp; ring
  have h₂ : s * v s = sv s := by
    unfold v sv
    split
    · rfl
    · field_simp; ring
  have he : d t * D m s t q = destN s t q (β s) (lam m s) (ν m) (dk m t) (θ m t) :=
    mul_div_cancel₀ _ (d_pos t ht).ne'
  have hx : (d t * denN (early m) t) * X m s t q (hat s) (Ttop m) =
      numX (early m) s t q (β s) (hat s) (T₁ (m-1)) (Ttop m) :=
    mul_div_cancel₀ _ (mul_pos (d_pos t ht) (den_pos (early m) t ht)).ne'
  unfold score cleared P Q
  dsimp only
  rw [← h₁,← h₂,← he,← hx]
  ring

theorem root_gain (m : ℕ) (s t q : ℝ) (hm : 12 ≤ m) (hs : 0 < s) (hs' : s < 1)
    (hs₀ : 1-(m:ℝ)/36 ≤ s) (he : t = 1/(m:ℝ)) (hq : 0 ≤ q) (hq' : q ≤ s-(1-s)*t)
    (hr : 0 ≤ (s-2*((1-s)*t))*(s-3*((1-s)*t))) :
    0 < h s t*(P m s t q+Q m s t q (cap s) (T₂ (m-1))-1)+(z s+b s t*M s t (W m)) := by
  have hh : (12:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < t := by rw [he]; exact one_div_pos.mpr (by linarith)
  have hu : t ≤ 1/12 := by rw [he]; exact (div_le_iff₀ (by linarith : (0:ℝ) < m)).mpr (by linarith)
  have hu' : (1-s)*t ≤ 1/36 := by
    rw [he,mul_one_div]
    exact (div_le_iff₀ (by linarith : (0:ℝ) < m)).mpr (by linarith)
  have hh' : 0 ≤ h s t := by unfold h; split <;> linarith
  have hd : 0 < vD s := by unfold vD; split <;> linarith
  have hl : 0 < score m s t q := by
    rw [he]
    exact score_pos m s q hm hs hs' hs₀ hq (by linarith [mul_nonneg (sub_nonneg.mpr hs'.le) ht.le])
  rw [scale_score m s t q hs hu] at hl
  have hz := pos_of_mul_pos_right hl (mul_pos (mul_pos hd (d_pos t hu)) (den_pos _ t hu)).le
  have hx := X_mono m s t q hm hs.le hs'.le ht hu hq' hr
  have hQ : Q m s t q (hat s) (Ttop m) ≤ Q m s t q (cap s) (T₂ (m-1)) := by
    unfold Q
    linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hs.le (sq_nonneg (v s)))]
  linarith only [hz,mul_le_mul_of_nonneg_left hQ hh']

end
end V6.Uniform
