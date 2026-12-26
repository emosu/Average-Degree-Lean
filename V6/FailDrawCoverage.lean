import V6.FailDrawFamilyCost

/-! Coverage at a fixed coloring and after averaging over the blank graph. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial FailDraw
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {L : V → ℝ} {α ε : ℝ}
  {R : Finset (Fin D)} {p : V × V}
namespace Data
variable (q : Data G P x y e false R l)


theorem point_full (h : G.Critical D) (hd : 64 ≤ D) (ep : 0 < ε) (lp : ∀ t, 0 ≤ L t)
    (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ)) :
    factor D 3 * q.mass L ≤ FailWalk.testCount (q.fullTests ε) +
      (2*ε*(D:ℝ)^3 + 14*(D:ℝ)^2) + totalFee G P x y (by omega) 3 := by
  rw [q.count_full,add_assoc (FailWalk.testCount q.preTests)]
  exact (q.point_pre hd lp cap (by simp)).trans (add_le_add
    (add_le_add le_rfl (q.extra_paid h ep cap)) le_rfl)

end Data

theorem mean_coverage_full (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (q : ∀ Q : Space P x y, Data G Q.val x y e false R l)
    (ep : 0 < ε) (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ)) :
    (1-13/(log D)^2)*mean (fun Q => (q Q).mass L) ≤
      mean (fun Q => FailWalk.testCount ((q Q).fullTests ε)) +
      (2*ε*(D:ℝ)^3 + 14*(D:ℝ)^2) + (D:ℝ)^2*(smallPrice D 3 (99*(log D)^2) + (log D)^2) := by
  have u := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun Q _ =>
      (q Q).point_full h hd ep lp cap) (Nat.cast_nonneg (Fintype.card (Space P x y)))
  have hp : (Fintype.card (Space P x y):ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    mul_div_assoc,add_div,add_div,mul_div_cancel_left₀ _ hp] at u
  rw [show 1-13/(log D)^2 = factor D 3 by unfold factor; norm_num]
  exact u.trans (add_le_add le_rfl (totalFee_mean h f (by omega) 3))

end
end V6.FailCover
