import V6.FailCostProduct

/-! Combined costs, including the two changes of weight. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

theorem cost_mean (blank : P.Blank x y) (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (ht : ∀ Q, 0 ≤ θ Q ∧ θ Q ≤ 1) (hp : ∀ Q, 0 ≤ H Q ∧ H Q ≤ D) :
    mean (fun Q : Space P x y => costs Q.val x A θ H) ≤
      mean (fun Q : Space P x y =>
        (((D:ℝ)+Aᶜ.card*θ Q.val)*(D+H Q.val)*((Aᶜ.card:ℝ)-C (Q.val.pathRecord x A)) +
          2*D*variation Q.val x A H + 10*(D:ℝ)^2*variation Q.val x A θ)/(D:ℝ)^3) := by
  have table := table_weighted blank ha hk (fun Q => (ht Q.val).1) (fun Q => (hp Q.val).1)
  have row := row_weighted blank ha hk (fun Q => (ht Q.val).1)
  have shift := row_shift blank ha hk θ
  have pt := sum_le_sum (s:=univ) (fun (Q : Space P x y) _ => cost_point hk ht hp Q.val x)
  unfold costs mean
  rw [← sum_div,← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ pt
  have pos : (0:ℝ) < Fintype.card (Space P x y) := Nat.cast_pos.mpr Fintype.card_pos
  unfold mean at table row shift
  simp only [← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right pos] at table row shift
  simp only [sum_add_distrib,← mul_sum]
  linarith only [table,row,shift]

theorem cost_zero {s : ℝ} (blank : P.Blank x y) (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (os : (Aᶜ.card:ℝ) ≤ s*D) :
    mean (fun Q : Space P x y => costs Q.val x A (fun _ => 0) (fun _ => A.card)) ≤
      mean (fun Q : Space P x y =>
        (1+A.card/(D:ℝ))*(s-C (Q.val.pathRecord x A)/D)) := by
  have k : (A.card:ℝ) ≤ D := Nat.cast_le.mpr ((card_le_univ _).trans (Fintype.card_fin D).le)
  have dp : 0 < (D:ℝ) := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega : 0 < A.card)) k
  refine (cost_mean (θ:=fun _ => 0) (H:=fun _ => A.card) blank ha hk
    (fun _ => ⟨le_rfl,zero_le_one⟩) (fun _ => ⟨Nat.cast_nonneg _,k⟩)).trans ?_
  unfold mean
  refine div_le_div_of_nonneg_right (sum_le_sum fun Q _ => ?_) (Nat.cast_nonneg _)
  simp only [const_var,mul_zero,add_zero]
  let c := C (Q.val.pathRecord x A)
  have h := mul_le_mul_of_nonneg_left os (show 0 ≤ (D:ℝ)+A.card by positivity)
  calc
    _ = ((D:ℝ)+A.card)*((Aᶜ.card:ℝ)-c)/((D:ℝ)*D) := by unfold c; field_simp; ring
    _ ≤ ((D:ℝ)+A.card)*(s*D-c)/((D:ℝ)*D) :=
      div_le_div_of_nonneg_right (by linarith only [h]) (by positivity)
    _ = _ := by unfold c; field_simp

end
end V6.FailDraw
