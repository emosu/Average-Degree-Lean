import V6.FailCostLevelBound

/-! The variation of the tilt is controlled by the same common
exceptional count as the changes in prefix membership. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

open FailWalk
open Persist (countZ)
variable {s : ℝ}

theorem tilt_variation (blank : P.Blank x y) (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (hs : 0 ≤ s) (hl : 0 < l)
    (drop : mean (fun Q : Space P x y => countZ Q.val x y e A n) ≤
      mean (fun Q : Space P x y => countZ Q.val x y e A (n+1)) + 2*D/l) :
    mean (fun Q : Space P x y => variation Q.val x A
      (fun C => tilt s (countZ C x y e A (n+1)/(D:ℝ)))) ≤
    (D:ℝ)*(4/l+4/(A.card:ℝ)+4/Real.sqrt D) := by
  let f := fun C : Color V D => countZ C x y e A (n+1)
  have cap := (card_le_univ A).trans (Fintype.card_fin D).le
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have fp (C) : 0 ≤ f C/D := div_nonneg (Nat.cast_nonneg _) dp.le
  have h := next_variation blank ha hk hl drop
  rw [← show (D:ℝ)^2*(4/l+4/(A.card:ℝ)+4/Real.sqrt D)/D =
    (D:ℝ)*(4/l+4/(A.card:ℝ)+4/Real.sqrt D) by field_simp; ring]
  refine le_trans ?_ (div_le_div_of_nonneg_right h dp.le)
  rw [← average_div]
  unfold mean
  refine div_le_div_of_nonneg_right (sum_le_sum fun Q _ => ?_) (Nat.cast_nonneg _)
  unfold FailDraw.variation
  rw [sum_div]
  refine sum_le_sum fun g _ => ?_
  unfold swing
  rw [div_right_comm _ (A.card:ℝ) (D:ℝ)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  have u := tilt_lipschitz hs (fp Q.val) (fp (Q.val.sweep x i g))
  rw [← sub_div,abs_div,abs_of_pos dp] at u
  exact u

end
end V6.FailDraw
