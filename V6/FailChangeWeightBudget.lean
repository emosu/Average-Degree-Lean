import V6.FailChangeWeightColor

/-! Sum the common weighted cost across the outside palette exactly.
All inside labels give zero linked mass. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

def variation (P : Color V D) (x : V) (A : Finset (Fin D)) (H : Color V D → ℝ) :=
  ∑ g ∈ Aᶜ, swing P x A H g

def budget (P : Color V D) (x : V) (A : Finset (Fin D)) (H : Color V D → ℝ) :=
  H P * ((Aᶜ.card:ℝ)-C (P.pathRecord x A)) + variation P x A H

theorem outside_eq (hk : 2 ≤ A.card) (P : Color V D) (x : V) :
    (∑ g ∈ Aᶜ, pairMean (linked (P.pathRecord x A g))) =
      C (P.pathRecord x A) := by
  rw [C_sum]
  apply sum_subset (subset_univ _)
  intro g _ h
  have m : g ∈ A := by simpa using h
  have eq : linked (P.pathRecord x A g) = fun _ _ => 0 := by
    funext i j
    exact linked_none _ (by rw [pathRecord,if_pos m])
  rw [eq,pairMean_unif (by rwa [Fintype.card_coe])]

theorem weighted_sum (blank : P.Blank x y) (ha : A = P.missing x)
    (hk : 2 ≤ A.card) (hp : ∀ Q : Space P x y, 0 ≤ H Q.val) :
    (∑ g ∈ Aᶜ, avg A (sweepLoss P x y H g)) ≤
      mean (fun Q : Space P x y => budget Q.val x A H) := by
  refine (sum_le_sum fun g hg => weighted_color blank ha hk hp hg).trans_eq ?_
  rw [← mean_finsum Aᶜ (fun Q : Space P x y => fun g => H Q.val *
    (1-pairMean (linked (Q.val.pathRecord x A g))) + swing Q.val x A H g)]
  congr 1
  funext Q
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,outside_eq hk]
  rfl

theorem sweepLoss_nn (hp : ∀ Q : Space P x y, 0 ≤ H Q.val) (g i j : Fin D) :
    0 ≤ sweepLoss P x y H g i j :=
  div_nonneg (sum_nonneg (fun Q _ => mul_nonneg (hp Q) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

theorem outside_nonneg (hk : 2 ≤ A.card) (P : Color V D) (x : V) :
    0 ≤ (Aᶜ.card:ℝ)-C (P.pathRecord x A) := by
  have h := sum_nonneg (s:=Aᶜ) fun g _ => FailWalk.linked_budget hk (P.pathRecord x A g)
  rwa [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,outside_eq hk] at h

end
end V6.FailDraw
