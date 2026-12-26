import V6.FailCostShift

/-! Sum the displacement terms over all prefix colors. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

omit [Fintype V] in
theorem swing_pos (P : Color V D) (x : V) (A : Finset (Fin D)) (θ : Color V D → ℝ)
    (c : Fin D) : 0 ≤ swing P x A θ c :=
  div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (Nat.cast_nonneg _)

omit [Fintype V] in
theorem variation_pos (P : Color V D) (x : V) (A : Finset (Fin D)) (θ : Color V D → ℝ) :
    0 ≤ variation P x A θ := sum_nonneg fun c _ => swing_pos P x A θ c

omit [Fintype V] in
theorem tableErr_eq (hk : 2 ≤ A.card) (P : Color V D) (x : V) (θ : Color V D → ℝ) :
    tableErr P x A θ = 2*(D:ℝ)*Aᶜ.card*variation P x A θ := by
  have eq (d : Fin D) : avg A (fun i _ => 2*D*|θ P - θ (P.sweep x i d)|) =
      2*D*swing P x A θ d := by
    rw [avg_smul,avg_first hk]
    rfl
  unfold tableErr variation
  simp_rw [eq,sum_const,nsmul_eq_mul]
  rw [← mul_sum,← mul_sum]
  ring

omit [Fintype V] in
theorem avg_prefixVar (hk : 2 ≤ A.card) (P : Color V D) (x : V) (θ : Color V D → ℝ)
    (g d : Fin D) :
    avg A (fun i j => 2*prefixVar P x A θ g d i j) =
      2*(swing P x A θ d + if g ∈ Aᶜ then 2*swing P x A θ g else 0) := by
  rw [avg_smul]
  unfold prefixVar
  by_cases gi : g ∈ A
  · simp only [prefixVar,mem_compl,gi,not_true_eq_false,if_false,if_true,add_zero]
    rw [avg_first hk]; rfl
  simp only [prefixVar,mem_compl,gi,not_false_eq_true,if_false,if_true]
  rw [avg_add,avg_add,avg_swap A (fun i _ => stepDiff P x θ g i),
    avg_first hk,avg_first hk,two_mul (swing P x A θ g)]
  rfl

omit [Fintype V] in
theorem rowExtra_eq (hk : 2 ≤ A.card) (P : Color V D) (x : V) (θ : Color V D → ℝ) :
    rowExtra P x A θ =
      2*(Aᶜ.card:ℝ)*(D + 2*(Aᶜ.card:ℝ))*variation P x A θ := by
  have row (d : Fin D) :
      (∑ g, ∑ _β ∈ Aᶜ, avg A (fun i j => 2*prefixVar P x A θ g d i j)) =
        Aᶜ.card*(2*((D:ℝ)*swing P x A θ d + 2*variation P x A θ)) := by
    simp_rw [avg_prefixVar hk,sum_const,nsmul_eq_mul]
    rw [← mul_sum,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
    rfl
  unfold rowExtra
  simp_rw [row]
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  unfold variation
  ring

def costs (P : Color V D) (x : V) (A : Finset (Fin D)) (θ H : Color V D → ℝ) :=
  (tableSum P x A θ H + rowSum P x A θ + tableErr P x A θ + rowErr P x A θ)/(D:ℝ)^3

end
end V6.FailDraw
