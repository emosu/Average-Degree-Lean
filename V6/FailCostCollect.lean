import V6.FailCostMain

/-! Scalar summation of the variation and prefix errors. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

open FailWalk

theorem collect_costs {Ω : Type} [Fintype Ω] {d l v : ℝ} (dp : 0 < d)
    (U W J K F X : Ω → ℝ)
    (drop : mean U ≤ mean W + 2*d/l)
    (hJ : mean J ≤ d^2*v+d^2*4/l) (hK : mean K ≤ d*v)
    (pt : ∀ Q, X Q ≤ F Q + 2*(U Q-W Q)/d + 2*J Q/d^2 + 10*K Q/d) :
    mean X ≤ mean F + 12*v + 12/l := by
  have ud : 2*(mean U-mean W)/d ≤ 4/l := by
    apply (div_le_iff₀ dp).mpr
    simp only [div_eq_mul_inv] at drop ⊢
    linarith only [drop]
  have jd : 2*mean J/d^2 ≤ 2*v+8/l := by
    apply (div_le_iff₀ (pow_pos dp 2)).mpr
    simp only [div_eq_mul_inv] at hJ ⊢
    linarith only [hJ]
  have kd : 10*mean K/d ≤ 10*v := by
    exact (div_le_iff₀ dp).mpr (by linarith only [hK])
  have bill : mean X ≤ mean F + 2*(mean U-mean W)/d + 2*mean J/d^2 + 10*mean K/d := by
    have u := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun Q _ => pt Q)
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card Ω))
    unfold mean
    simp only [sum_add_distrib,← sum_div,← mul_sum,sum_sub_distrib] at u
    refine u.trans_eq ?_
    ring
  simp only [div_eq_mul_inv] at ud jd kd bill ⊢
  linarith only [ud,jd,kd,bill]

theorem add_costs {d a u w j k f : ℝ} (dp : 0 < d)
    (main : a/d^3 ≤ f+2*(u-w)/d) :
    (a+2*d*j+10*d^2*k)/d^3 ≤ f+2*(u-w)/d+2*j/d^2+10*k/d := by
  rw [add_div,add_div,show 2*d*j/d^3 = 2*j/d^2 by field_simp; ring,
    show 10*d^2*k/d^3 = 10*k/d by field_simp; ring]
  exact add_le_add (add_le_add main le_rfl) le_rfl

end
end V6.FailDraw
