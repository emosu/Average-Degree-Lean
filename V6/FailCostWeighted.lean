import V6.FailCostChange

/-! Weighted table and row totals after substitution in the four
membership patterns. Both use the same two-sweep bound. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

theorem weight_pos (ht : ∀ Q : Space P x y, 0 ≤ θ Q.val) (s : Bool)
    (Q : Space P x y) : 0 ≤ weight θ s Q.val := by
  unfold weight
  split
  · exact zero_le_one
  exact add_nonneg zero_le_one (ht Q)

theorem table_weighted (blank : P.Blank x y) (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (ht : ∀ Q : Space P x y, 0 ≤ θ Q.val) (hp : ∀ Q : Space P x y, 0 ≤ H Q.val) :
    mean (fun Q : Space P x y => tableSum Q.val x A θ H) ≤
      A.card*mean (fun Q : Space P x y => budget Q.val x A (heavier θ H true)) +
      Aᶜ.card*mean (fun Q : Space P x y => budget Q.val x A (heavier θ H false)) := by
  have nn (s : Bool) (Q : Space P x y) : 0 ≤ heavier θ H s Q.val :=
    mul_nonneg (weight_pos ht s Q) (hp Q)
  rw [table_change blank ha,sum_comm]
  refine le_trans (sum_le_sum (fun g hg => label_table hk
    (fun s => sweepLoss P x y (heavier θ H s) g)
    (fun s => sweepLoss_nn (nn s) g) (mem_compl.mp hg))) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (weighted_sum blank ha hk (nn true))
    (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left (weighted_sum blank ha hk (nn false))
    (Nat.cast_nonneg _))

theorem row_weighted (blank : P.Blank x y) (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (ht : ∀ Q : Space P x y, 0 ≤ θ Q.val) :
    mean (fun Q : Space P x y => rowSum Q.val x A θ) ≤
      D*(A.card*mean (fun Q : Space P x y => budget Q.val x A (weight θ true)) +
      Aᶜ.card*mean (fun Q : Space P x y => budget Q.val x A (weight θ false))) := by
  rw [row_change blank ha]
  have swap (f : Fin D → Fin D → Fin D → ℝ) :
      (∑ d, ∑ g, ∑ β ∈ Aᶜ, f d g β) = ∑ β ∈ Aᶜ, ∑ d, ∑ g, f d g β := by
    rw [sum_comm (s:=Aᶜ)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [swap]
  refine le_trans (sum_le_sum (fun β _ => label_row hk
    (fun s i j => sweepLoss P x y (weight θ s) β j i)
    (fun s i j => sweepLoss_nn (weight_pos ht s) β j i))) ?_
  simp_rw [avg_swap A (sweepLoss P x y (weight θ true) _),
    avg_swap A (sweepLoss P x y (weight θ false) _)]
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left (weighted_sum blank ha hk (weight_pos ht true))
    (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left (weighted_sum blank ha hk (weight_pos ht false))
    (Nat.cast_nonneg _))

end
end V6.FailDraw
