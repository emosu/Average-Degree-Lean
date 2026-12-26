import V6.FailCostVariation

/-! Compare the variations of consecutive levels before normalization.
Both endpoint gaps average to the same value by the sweep permutation. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

open Persist

theorem average_div {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (b : ℝ) :
    mean (fun Q => f Q/b) = mean f/b := by unfold mean; rw [← sum_div,div_right_comm]

theorem variation_mean (P : Color V D) (x y : V) (A : Finset (Fin D))
    (H : Color V D → ℝ) :
    mean (fun Q : Space P x y => variation Q.val x A H) =
      (∑ i ∈ A, ∑ c ∈ Aᶜ, mean (fun Q : Space P x y =>
        |H Q.val-H (Q.val.sweep x i c)|))/(A.card:ℝ) := by
  unfold FailDraw.variation swing
  simp only [← sum_div]
  rw [average_div]
  simp_rw [mean_finsum]
  rw [sum_comm]

theorem adjacent (blank : P.Blank x y) (hi : P.miss x i) (e c : Fin D)
    (A : Finset (Fin D)) (n : ℕ) :
    mean (fun Q : Space P x y =>
      |countZ Q.val x y e A n-countZ (Q.val.sweep x i c) x y e A n|) ≤
      mean (fun Q : Space P x y => diff Q.val x y e A n i c) +
      2*(mean (fun Q : Space P x y => countZ Q.val x y e A n) -
        mean (fun Q : Space P x y => countZ Q.val x y e A (n+1))) := by
  let U := fun Q : Space P x y => countZ Q.val x y e A n
  let Z := fun Q : Space P x y => countZ Q.val x y e A (n+1)
  let π := perm blank hi c
  have mono (Q) : Z Q ≤ U Q := Nat.cast_le.mpr (card_le_card (Persist.monotone _ _ _ _ _ _ _ _))
  have le (Q) : |U Q-U (π Q)| ≤
      |Z Q-Z (π Q)| + ((U Q-Z Q)+(U (π Q)-Z (π Q))) := by
    apply abs_le.mpr
    have h := abs_le.mp (le_refl |Z Q-Z (π Q)|)
    constructor <;> linarith only [h.1,h.2,mono Q,mono (π Q)]
  have a := sum_le_sum (s:=univ) fun Q _ => le Q
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    Equiv.sum_comp π U,Equiv.sum_comp π Z] at a
  change mean (fun Q => |U Q-U (π Q)|) ≤
    mean (fun Q => |Z Q-Z (π Q)|) + 2*(mean U-mean Z)
  unfold mean
  rw [← sub_div,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [a]) (Nat.cast_nonneg _)

end
end V6.FailDraw
