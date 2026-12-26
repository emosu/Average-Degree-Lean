import V6.FailVariation
import V6.FailBias
namespace V6.Persist
open Color Row Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
  {x y z v u t : V} {e a i c ξ : Fin D} {j l : ℕ} {fixed : Bool}
  {A I H O W F : Finset (Fin D)}

private theorem scalar {k d b l C : ℝ} (hd : 0 < d) (hk : 0 < k) (hb : 0 ≤ b)
    (hl : 0 < l) (hc : C ≤ k*b*b)
    (hs : C ≤ 2*(k*b*(2*d/l)+2*d*(k+b))) :
    C ≤ k*b*d*(4/l+4/k+4/Real.sqrt d) := by
  have sp := Real.sqrt_pos.mpr hd
  have eq : d * (4/Real.sqrt d) = 4*Real.sqrt d := by
    rw [← mul_div_assoc,div_eq_iff sp.ne']
    nlinarith [Real.sq_sqrt hd.le]
  by_cases small : b ≤ Real.sqrt d
  · refine hc.trans ?_
    rw [mul_assoc (k*b) d]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_add,eq]
    linarith only [small,sp,show 0 ≤ d*(4/l+4/k) by positivity]
  · refine hs.trans ?_
    have r : d ≤ b*Real.sqrt d := by
      exact (Real.mul_self_sqrt hd.le).symm.le.trans
        (mul_le_mul_of_nonneg_right (le_of_not_ge small) sp.le)
    conv_rhs => rw [mul_add,mul_add]
    rw [show k*b*d*(4/k) = 4*d*b by field_simp; ring,
      show k*b*d*(4/Real.sqrt d) = k*b*(4*Real.sqrt d) by rw [mul_assoc (k*b),eq]]
    have a := mul_le_mul_of_nonneg_left r hk.le
    simp only [div_eq_mul_inv]
    linarith only [a]

theorem variation_bound (h : P.Blank x y) (ha : A = P.missing x) (e : Fin D)
    (j : ℕ) (hd : 0 < D) (hk : 0 < A.card) (hl : 0 < l)
    (drop : mean (fun q : Space P x y => countZ q.val x y e A j) ≤
      mean (fun q : Space P x y => countZ q.val x y e A (j+1)) + 2*D/l) :
    variation P x y e A j ≤ A.card*(Aᶜ.card:ℝ)*D*(4/l+4/(A.card:ℝ)+4/Real.sqrt D) := by
  refine scalar (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hk) (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr hl) (change_cap h ha e j) ((change_sum h ha e j).trans ?_)
  gcongr
  linarith only [drop]

end
end V6.Persist

namespace V6.FailWalk

theorem tilt_lipschitz {s z w : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    |tilt s z - tilt s w| ≤ |z-w| := by
  have eq : tilt s z - tilt s w = (z-w)*(slope s / ((1+z)*(1+w))) := by
    unfold tilt
    field_simp
    ring
  have p : 0 ≤ slope s := by unfold slope; positivity
  have cap : slope s ≤ 1 := by
    unfold slope
    exact (div_le_one (by positivity)).mpr (by linarith)
  rw [eq,abs_mul,abs_of_nonneg (show 0 ≤ slope s / ((1+z)*(1+w)) by positivity)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (by positivity)).mpr
    (by nlinarith [mul_nonneg hz hw]))
end V6.FailWalk