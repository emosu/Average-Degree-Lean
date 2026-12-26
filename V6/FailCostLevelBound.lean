import V6.FailCostLevel

/-! The weight displacement and the loss of one failure level. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

open FailWalk
open Persist (countZ diff variation_bound)
variable {s : ℝ}

theorem next_variation (blank : P.Blank x y) (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (hl : 0 < l)
    (drop : mean (fun Q : Space P x y => countZ Q.val x y e A n) ≤
      mean (fun Q : Space P x y => countZ Q.val x y e A (n+1)) + 2*D/l) :
    mean (fun Q : Space P x y => variation Q.val x A
      (fun C => countZ C x y e A (n+1))) ≤
    (D:ℝ)^2*(4/l+4/(A.card:ℝ)+4/Real.sqrt D) := by
  have cap := (card_le_univ A).trans (Fintype.card_fin D).le
  have dpos : 0 < D := by omega
  have kp : 0 < A.card := by omega
  rw [variation_mean,div_le_iff₀ (Nat.cast_pos.mpr kp : (0:ℝ) < A.card)]
  refine (variation_bound blank ha e n dpos kp hl drop).trans ?_
  have le : (Aᶜ.card:ℝ) ≤ D := Nat.cast_le.mpr
    ((card_le_univ _).trans (Fintype.card_fin D).le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg A.card)) (Nat.cast_nonneg D))
    (show 0 ≤ 4/l+4/(A.card:ℝ)+4/Real.sqrt D by positivity)).trans_eq ?_
  ring

theorem prev_variation (blank : P.Blank x y) (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (hl : 0 < l)
    (drop : mean (fun Q : Space P x y => countZ Q.val x y e A n) ≤
      mean (fun Q : Space P x y => countZ Q.val x y e A (n+1)) + 2*D/l) :
    mean (fun Q : Space P x y => variation Q.val x A (fun C => countZ C x y e A n)) ≤
      (D:ℝ)^2*(4/l+4/(A.card:ℝ)+4/Real.sqrt D) + (D:ℝ)^2*4/l := by
  have nxt := next_variation blank ha hk hl drop
  rw [variation_mean] at nxt ⊢
  have step := sum_le_sum (s:=A) fun i hi => sum_le_sum (s:=Aᶜ) fun c _ =>
    adjacent blank (mem_missing.mp (ha ▸ hi)) e c A n
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at step
  have kp : (0:ℝ) < A.card := Nat.cast_pos.mpr (by omega)
  have le : (Aᶜ.card:ℝ) ≤ D := Nat.cast_le.mpr
    ((card_le_univ _).trans (Fintype.card_fin D).le)
  refine (div_le_div_of_nonneg_right step kp.le).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ kp.ne']
  refine add_le_add nxt ?_
  calc
    _ ≤ (Aᶜ.card:ℝ)*(2*(2*D/l)) := mul_le_mul_of_nonneg_left (by linarith only [drop])
      (Nat.cast_nonneg _)
    _ ≤ (D:ℝ)*(2*(2*D/l)) := mul_le_mul_of_nonneg_right le (by positivity)
    _ = _ := by ring

end
end V6.FailDraw
