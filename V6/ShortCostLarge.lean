import V6.ShortCostEnd

/-! The case m ≥ 12. The two quadratics in t share a single linear
upper bound after using t ≤ 1/12 in their quadratic terms. -/
namespace V6.ShortCost
noncomputable section
set_option maxHeartbeats 2000000

variable {s r u p w R l t y : ℝ}

private theorem large_lines (hs : 0 ≤ s) (hy : 0 ≤ y) (ey : y = 1-s)
    (ht : 0 ≤ t) (ht' : t ≤ 1/12) :
    (s-2*y*t) + (9*s+(21*y+2*s)*t)^2/36 ≤ s+(9*s^2+13*t)/4 ∧
    (s-2*y*t)*(1+3*y*t+2*s*t) + (9*s+(21*y-9*s/10)*t)^2/36 ≤
      s+(9*s^2+13*t)/4 := by
  let b := -2*y + 27/2*s*y + 8/5*s^2 + 49/48*y^2
  have z : b ≤ 13/4 := by
    unfold b
    rw [ey]
    linarith only [sq_nonneg (s-1615/2611)]
  have a₁ : -2*y+s*(21*y+2*s)/2+(21*y+2*s)^2/432 ≤ b := by
    unfold b
    linarith only [mul_nonneg hs hy,sq_nonneg s]
  have a₂ : -2*y+3*s*y+2*s^2+s*(21*y-9*s/10)/2+(21*y-9*s/10)^2/432 ≤ b := by
    unfold b
    linarith only [mul_nonneg hs hy,sq_nonneg s]
  have g := mul_nonneg ht (sub_nonneg.mpr ht')
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (a₁.trans z) ht,
      mul_nonneg g (sq_nonneg (21*y+2*s))]
  · linarith only [mul_le_mul_of_nonneg_right (a₂.trans z) ht,
      mul_nonneg g (sq_nonneg (21*y-9*s/10)),
      mul_nonneg (mul_nonneg hy ht) (show 0 ≤ 3*y*t+2*s*t by positivity)]

theorem large (hR : 0 ≤ R) (hr : R ≤ r) (er : r = s-2*u)
    (hu : 0 ≤ u) (eu : u = y*t) (hy : 0 ≤ y) (ey : y = 1-s)
    (ht : 0 ≤ t) (ht' : t ≤ 1/12) (hp : 9*t/10 ≤ p)
    (hp' : p ≤ t) (ew : w = 20+6*p) :
    expression s r u p w 2 (2*p) R l ≤ s+(9*s^2+13*t)/4 := by
  have rn := hR.trans hr
  have rs : r ≤ s := by linarith
  have sn := rn.trans rs
  have pn : 0 ≤ p := by linarith
  have wn : 0 ≤ w := by linarith
  have wt : w+2*p ≤ 21 := by linarith
  have za : 9*s+w*u+r*(2*p) ≤ 9*s+(21*y+2*s)*t := by
    linarith only [eu,mul_le_mul_of_nonneg_right (show w ≤ 21 by linarith) hu,
      mul_le_mul rs hp' pn sn]
  have zb : 9*s+w*u-r*p ≤ 9*s+(21*y-9*s/10)*t := by
    have rp := congrArg (fun q : ℝ => q*p) er
    dsimp only at rp
    linarith only [rp,eu,mul_le_mul_of_nonneg_right wt hu,mul_le_mul_of_nonneg_left hp sn]
  have zp : 0 ≤ 9*s+w*u-r*p := by
    linarith only [sn,mul_nonneg wn hu,
      mul_le_mul rs (hp'.trans ht') pn sn]
  obtain ⟨la,lb⟩ := large_lines sn hy ey ht ht'
  have eq : r = s-2*y*t := by rw [er,eu]; ring
  apply endpoints hR hr
  · unfold left
    linarith only [eq,la,pow_le_pow_left₀ (by positivity) za 2]
  · unfold right
    have b : s+2*(s-3*u)*p ≤ s+2*s*t := by
      linarith only [mul_nonneg hu pn,mul_le_mul_of_nonneg_left hp' sn]
    have c : r*(1-s+(1+2)*u)+r*(s+2*(s-3*u)*p) ≤ (s-2*y*t)*(1+3*y*t+2*s*t) := by
      rw [← eq,mul_assoc (3:ℝ) y t,← eu]
      linarith only [mul_le_mul_of_nonneg_left b rn]
    linarith only [lb,c,pow_le_pow_left₀ zp zb 2]

end
end V6.ShortCost
