import V6.FailCostMean

/-! Normalizing the leading term and passing from the preceding level
to the chosen one. Marks have no variation error. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

open FailWalk
variable {s : ℝ}

theorem tilt_le_one (hs : 0 ≤ s) {z : ℝ} (hz : 0 ≤ z) : tilt s z ≤ 1 := by
  have a : slope s ≤ 1 := by
    unfold slope
    exact (div_le_one (by positivity)).mpr (by linarith)
  exact (div_le_one (by positivity)).mpr (by linarith [mul_le_mul_of_nonneg_right a hz])

theorem tilt_main {d o a b c : ℝ} (dp : 0 < d) (os : o ≤ s*d) (co : c ≤ o)
    (cp : 0 ≤ c) (hs : 0 ≤ s) (hu : s ≤ 1) (op : 0 ≤ o)
    (ap : 0 ≤ a) (ab : a ≤ b) :
    (d+o*tilt s (a/d))*(d+b)*(o-c)/d^3 ≤
      affine s (a/d)*(s-c/d)+2*(b-a)/d := by
  let t := tilt s (a/d)
  have tp : 0 ≤ t := tilt_nonneg hs (div_nonneg ap dp.le)
  have tu : t ≤ 1 := tilt_le_one hs (div_nonneg ap dp.le)
  have bp := ap.trans ab
  have fs : o/d ≤ s := (div_le_iff₀ dp).mpr os
  have fn : 0 ≤ o/d-c/d := sub_nonneg.mpr (div_le_div_of_nonneg_right co dp.le)
  have sn : 0 ≤ s-c/d := by linarith
  have su : s-c/d ≤ 1 := by linarith [div_nonneg cp dp.le]
  have wt : (1+s*t)*(s-c/d) ≤ 2 :=
    (mul_le_of_le_one_right (by positivity) su).trans
      (by linarith [mul_le_of_le_one_right hs tu])
  calc
    _ = (1+o/d*t)*(1+b/d)*(o/d-c/d) := by rw [← div_self dp.ne']; unfold t; simp only [div_eq_mul_inv,inv_pow]; ring
    _ ≤ (1+s*t)*(1+b/d)*(s-c/d) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right fs tp)) (by positivity))
        (sub_le_sub_right fs _) fn (by positivity)
    _ = affine s (a/d)*(s-c/d) + ((1+s*t)*(s-c/d))*((b-a)/d) := by
      rw [affine_eq hs (div_nonneg ap dp.le)]
      unfold t
      ring
    _ ≤ _ := add_le_add le_rfl (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right wt (div_nonneg (sub_nonneg.mpr ab) dp.le))

theorem cost_marks (blank : P.Blank x y) (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (os : (Aᶜ.card:ℝ) ≤ s*D) (hs : 0 ≤ s) (hu : s ≤ 1) :
    mean (fun Q : Space P x y => costs Q.val x A
      (fun _ => tilt s (A.card/(D:ℝ))) (fun _ => A.card)) ≤
      mean (fun Q : Space P x y =>
        affine s (A.card/(D:ℝ))*(s-C (Q.val.pathRecord x A)/D)) := by
  have k : (A.card:ℝ) ≤ D := Nat.cast_le.mpr ((card_le_univ _).trans (Fintype.card_fin D).le)
  have dp : 0 < (D:ℝ) := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega : 0 < A.card)) k
  have z : 0 ≤ A.card/(D:ℝ) := by positivity
  refine (cost_mean (θ:=fun _ => tilt s (A.card/(D:ℝ))) (H:=fun _ => A.card) blank ha hk
    (fun _ => ⟨tilt_nonneg hs z,tilt_le_one hs z⟩) (fun _ => ⟨Nat.cast_nonneg _,k⟩)).trans ?_
  unfold mean
  refine div_le_div_of_nonneg_right (sum_le_sum fun Q _ => ?_) (Nat.cast_nonneg _)
  have cp : 0 ≤ C (Q.val.pathRecord x A) := by
    rw [C_sum]
    have m : 2 ≤ Fintype.card A := by rwa [Fintype.card_coe]
    refine sum_nonneg fun c _ => ?_
    rw [← pairMean_unif m 0]
    exact pairMean_mono m fun i j _ => linked_nonneg _ _ _
  have le := tilt_main dp os (sub_nonneg.mp (outside_nonneg hk Q.val x)) cp hs hu
    (Nat.cast_nonneg _) (Nat.cast_nonneg A.card) le_rfl
  simpa only [const_var,mul_zero,add_zero,sub_self,zero_div] using le

end
end V6.FailDraw
