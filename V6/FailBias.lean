import V6.Tail
import V6.ForcedPairs
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}

def slope (s : ℝ) := 4/(11+3*s)
def tilt (s z : ℝ) := slope s * z/(1+z)
def affine (s z : ℝ) := 1+(1+Weights.c s)*z
def net (s z f : ℝ) := max 0 ((1+tilt s z)*f - tilt s z)

theorem affine_eq (hs : 0 ≤ s) (hz : 0 ≤ z) :
    affine s z = (1+z)*(1+s*tilt s z) := by
  unfold affine Weights.c tilt slope
  field_simp
  ring

theorem tilt_nonneg (hs : 0 ≤ s) (hz : 0 ≤ z) : 0 ≤ tilt s z := by
  unfold tilt slope
  positivity

theorem affine_lower (hs : 0 ≤ s) (hz : 0 ≤ z) : 1+z ≤ affine s z := by
  rw [affine_eq hs hz]
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
    (mul_nonneg hs (tilt_nonneg hs hz)))

theorem tilt_quad (hs : 0 ≤ s) (hs' : s ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    z*(1+tilt s z)^2 ≤ 4*tilt s z*affine s z := by
  have ph : 0 ≤ slope s := by unfold slope; positivity
  have t := tilt_nonneg hs hz
  have cap : tilt s z ≤ slope s/2 := by
    rw [tilt,div_le_iff₀ (by positivity : 0 < 1+z)]
    linarith only [mul_le_mul_of_nonneg_left hz' ph]
  have ep : (1+slope s/2)^2 ≤ 4*slope s*(1+s*(slope s/2)) := by
    rw [← sub_nonneg]
    have eq : 4*slope s*(1+s*(slope s/2))-(1+slope s/2)^2 =
        (1-s)*(7+9*s)/(11+3*s)^2 := by
      unfold slope
      field_simp
      ring
    rw [eq]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hs') (by positivity)) (sq_nonneg _)
  have scale : 4*slope s*s ≤ 2 := by
    unfold slope
    field_simp
    rw [div_le_iff₀ (by positivity : 0 < 11+3*s)]
    linarith
  have aux : (1+tilt s z)^2 ≤ 4*slope s*(1+s*tilt s z) := by
    have h := mul_nonneg (sub_nonneg.mpr cap)
      (show 0 ≤ 2+slope s/2+tilt s z-4*slope s*s by linarith)
    linarith only [ep,h]
  rw [affine_eq hs hz]
  refine (mul_le_mul_of_nonneg_left aux hz).trans_eq ?_
  unfold tilt
  field_simp
  ring

theorem net_le (hs : 0 ≤ s) (hz : 0 ≤ z) (hf : 0 ≤ f) (hf' : f ≤ 1) :
    net s z f ≤ f := by
  exact max_le hf (by linarith only [mul_le_mul_of_nonneg_left hf' (tilt_nonneg hs hz)])

theorem net_square (hs : 0 ≤ s) (hs' : s ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) (f : ℝ) :
    z * net s z f ≤ affine s z * f^2 := by
  have bp : 0 < affine s z := lt_of_lt_of_le (by positivity) (affine_lower hs hz)
  unfold net
  rcases le_total ((1+tilt s z)*f - tilt s z) 0 with h|h
  · rw [max_eq_left h,mul_zero]
    positivity
  rw [max_eq_right h]
  apply le_of_mul_le_mul_left _ (show 0 < 4*affine s z by positivity)
  linarith only [mul_le_mul_of_nonneg_left (tilt_quad hs hs' hz hz') hz,
    sq_nonneg (2*affine s z*f-z*(1+tilt s z))]

end
end V6.FailWalk