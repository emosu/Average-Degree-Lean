import V6.FailCostVariation

/-! The variation of the product of the tilt and the available count. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

omit [Fintype V] in
theorem product_step {z w a b : ℝ} (hz : 0 ≤ z) (zu : z ≤ 1)
    (hb : 0 ≤ b) (bu : b ≤ D) :
    |(1+z)*a-(1+w)*b| ≤ 2*|a-b|+(D:ℝ)*|z-w| := by
  have h : (1+z)*a-(1+w)*b = (1+z)*(a-b)+b*(z-w) := by ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg (add_nonneg zero_le_one hz)]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right bu (abs_nonneg _))

omit [Fintype V] in
theorem product_var (ht : ∀ Q, 0 ≤ θ Q ∧ θ Q ≤ 1)
    (hp : ∀ Q, 0 ≤ H Q ∧ H Q ≤ D) (P : Color V D) (x : V) (A : Finset (Fin D)) :
    variation P x A (heavier θ H false) ≤ 2*variation P x A H + D*variation P x A θ := by
  unfold variation
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  unfold swing
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,mul_sum,mul_sum,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  exact product_step (ht P).1 (ht P).2 (hp (P.sweep x i g)).1 (hp (P.sweep x i g)).2

omit [Fintype V] in
theorem weight_var (P : Color V D) (x : V) (A : Finset (Fin D)) (θ : Color V D → ℝ) :
    variation P x A (weight θ false) = variation P x A θ := by
  simp [variation,swing,weight]

omit [Fintype V] in
theorem const_var (P : Color V D) (x : V) (A : Finset (Fin D)) (c : ℝ) :
    variation P x A (fun _ => c) = 0 := by simp [variation,swing]

theorem cost_point (hk : 2 ≤ A.card) (ht : ∀ Q, 0 ≤ θ Q ∧ θ Q ≤ 1)
    (hp : ∀ Q, 0 ≤ H Q ∧ H Q ≤ D) (P : Color V D) (x : V) :
    A.card*budget P x A (heavier θ H true) +
      Aᶜ.card*budget P x A (heavier θ H false) +
      D*(A.card*budget P x A (weight θ true) + Aᶜ.card*budget P x A (weight θ false)) +
      tableErr P x A θ + rowExtra P x A θ ≤
    ((D:ℝ)+Aᶜ.card*θ P)*(D+H P)*((Aᶜ.card:ℝ)-C (P.pathRecord x A)) +
      2*D*variation P x A H + 10*(D:ℝ)^2*variation P x A θ := by
  have eq : (A.card:ℝ) = D-(Aᶜ.card:ℝ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show A.card+Aᶜ.card = D by simp)
  have le : (Aᶜ.card:ℝ) ≤ D := Nat.cast_le.mpr
    ((card_le_univ _).trans (Fintype.card_fin D).le)
  have p := mul_le_mul_of_nonneg_left (product_var ht hp P x A)
    (Nat.cast_nonneg (α:=ℝ) Aᶜ.card)
  have a : heavier θ H true = H := by funext Q; simp [heavier,weight]
  have b : weight θ true = fun _ => 1 := rfl
  rw [a,b,tableErr_eq hk,rowExtra_eq hk]
  unfold budget
  rw [weight_var,const_var,eq]
  have av := mul_le_mul_of_nonneg_right le (variation_pos P x A H)
  have bv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg D))
    (variation_pos P x A θ)
  have cv := mul_le_mul_of_nonneg_right (mul_self_le_mul_self (Nat.cast_nonneg _) le)
    (variation_pos P x A θ)
  rw [show heavier θ H false P = (1+θ P)*H P from rfl,show weight θ false P = 1+θ P from rfl]
  simp only [one_mul,add_zero]
  linarith only [av,bv,cv,p]

end
end V6.FailDraw
