import V6.LowCoefBase

/-! The epsilon correction in the weight split. Clear the positive
denominators first, so that no square roots are needed in the AM-GM step. -/
namespace V6.LowCoef
noncomputable section
set_option maxHeartbeats 2800000
variable {r v D : ℝ}

private theorem five_sq (r v u w : ℝ) (hr : 0 < r) (hv : 0 < v)
    (hu : 0 < u) (hw : 0 < w) :
    25 * (r*v*u*w) ≤ (u*w + 3*r*v + (r*w+v*u)) ^ 2 := by
  let X := u*w + 3*r*v
  let Y := r*w + v*u
  let m := r*v*u*w
  have x : 0 < X := by unfold X; positivity
  have y : 0 < Y := by unfold Y; positivity
  have z : 0 < m := by unfold m; positivity
  have A : 9*m ≤ X^2 := by
    unfold X m
    nlinarith only [sq_nonneg (u*w-(3/2)*r*v),sq_nonneg (r*v)]
  have B : 4*m ≤ Y^2 := by
    unfold Y m
    nlinarith only [sq_nonneg (r*w-v*u)]
  have C : 6*m ≤ X*Y := by
    have h := mul_le_mul A B (by positivity) (sq_nonneg _)
    by_contra lt
    have neg := lt_of_not_ge lt
    have gap := mul_pos (sub_pos.mpr neg) (show 0 < 6*m + X*Y by positivity)
    nlinarith only [gap,h]
  change 25*m ≤ (X+Y)^2
  nlinarith only [A,B,C]

private theorem Range.oscale (h : Range r v) :
    omg r*(1-3*r) = r*(1-2*r) := div_mul_cancel₀ _ h.three.ne'

theorem Range.sep (h : Range r v) :
    25*eps r v^2*(omg r*omg v) ≤ (omg v-omg r)^2 := by
  let u := 1-3*r
  let w := 1-3*v
  let R := 1-2*r
  let S := 1-2*v
  let Z := u*w+3*r*v+(r*w+v*u)
  have hu : 0 < u := h.three
  have hw : 0 < w := h.flip.three
  have hR : 0 < R := h.two
  have hS : 0 < S := h.flip.two
  have hd : 0 < hh r v := h.hpos
  have s : R*S ≤ hh r v^2 := by
    unfold R S hh
    nlinarith only [sq_nonneg (r-v)]
  have b : 25*(r*v*u*w) ≤ Z^2 := five_sq _ _ _ _ h.rp h.vp hu hw
  have t := mul_le_mul b s (mul_pos hR hS).le (sq_nonneg _)
  have eg : eps r v * hh r v = v-r := div_mul_cancel₀ _ hd.ne'
  have dif : (omg v - omg r) * (u*w) = (v-r)*Z := by
    calc
      _ = omg v*w*u - omg r*u*w := by ring
      _ = v*S*u - r*R*w := by rw [show omg v*w = v*S from h.flip.oscale,
        show omg r*u = r*R from h.oscale]
      _ = _ := by unfold u w R S Z; unfold u w; ring
  apply le_of_mul_le_mul_right _ (show 0 < hh r v^2 * (u*w)^2 by positivity)
  calc
    _ = (eps r v * hh r v)^2 * (25*(r*v*u*w) * (R*S)) := by
      calc
        _ = (eps r v * hh r v)^2 * (25*((omg r*u)*(omg v*w)*u*w)) := by ring
        _ = _ := by rw [show omg r*u = r*R from h.oscale,
          show omg v*w = v*S from h.flip.oscale]; ring
    _ ≤ (v-r)^2 * (Z^2 * hh r v^2) := by
      rw [eg]
      exact mul_le_mul_of_nonneg_left t (sq_nonneg _)
    _ = ((v-r)*Z)^2 * hh r v^2 := by ring
    _ = _ := by rw [← dif]; ring

theorem Range.T_bound (h : Range r v) :
    (1+|eps r v|) * T r v ≤ c := by
  have p := mul_pos h.opos h.flip.opos
  have loss : 2*(omg r*omg v)*(1+12*eps r v^2) ≤ omg r^2 + omg v^2 := by
    nlinarith only [h.sep,mul_nonneg (sq_nonneg (eps r v)) p.le]
  have sq : 1+|eps r v| ≤ 1+12*eps r v^2+1/48 := by
    nlinarith only [sq_nonneg (|eps r v|-(1/24)),sq_abs (eps r v)]
  have tv : (1+12*eps r v^2)*T r v ≤ 1 := by
    unfold T
    rw [← mul_div_assoc,div_le_iff₀ h.den]
    linarith only [loss]
  have b := mul_le_mul_of_nonneg_right sq h.tpos.le
  unfold c
  linarith only [b,tv,h.tle]

theorem Range.weight_abs (h : Range r v) :
    2 * F r v * U r v * V r v * (1+|eps r v|) ≤ c*(1-a r^2) := by
  rw [h.weight_identity]
  have p := mul_le_mul_of_nonneg_left h.T_bound h.one_a
  have b := mul_nonneg (mul_nonneg (mul_nonneg h.one_a (sq_nonneg (eps r v))) h.tpos.le)
    (show 0 ≤ 1+|eps r v| by positivity)
  linarith only [p,b]

theorem Range.weight_one (h : Range r v) :
    2 * F r v * U r v * V r v ≤ 1 := by
  rw [h.weight_identity]
  have p := mul_nonneg (mul_nonneg h.one_a (sq_nonneg (eps r v))) h.tpos.le
  have q := mul_nonneg (sq_nonneg (a r)) h.tpos.le
  linarith only [p,q,h.tle]

end
end V6.LowCoef
