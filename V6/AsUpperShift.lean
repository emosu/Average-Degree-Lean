import V6.AsUpperT
import V6.AsMarkBase

/-! The shifted intermediate square has an explicit error of at most
six times the number of vertices divided by the maximum degree. -/
namespace V6.Asym
open Graph Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {G : Graph V} {D M : ℕ} {x : V}


private theorem indicator_le (m : ℕ) : Weights.I m ≤ 1 := by
  unfold Weights.I
  split <;> norm_num

theorem shift_point (m : ℕ) (r : ℝ) (u : r ≤ 1) :
    (D1 m - 6/25*r)^2 ≤ Weights.Dc m ^ 2 +
      2*(6/25)*(99/100)*(Weights.I m-r) + (6/25)^2 * (r^2 - Weights.I m ^ 2) := by
  have h : D1 m * (Weights.I m-r) ≤ 99/100 * (Weights.I m-r) := by
    by_cases hz : m = 0
    · rw [hz,show D1 0 = 99/100 by norm_num [D1]]
    have hn : D1 m ≤ 99/100 := max_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    exact mul_le_mul_of_nonneg_right hn (by rw [Weights.I,if_neg hz]; linarith)
  change _ ≤ (D1 m - 6/25*Weights.I m)^2 + _ + _
  linarith only [h]

theorem shift (h : G.Critical D) :
    (∑ x, (D' G D x)^2) ≤ (∑ x, Weights.Dc (G.p D x)^2) +
      (6/(D:ℝ))*Fintype.card V := by
  let f (x : V) := Weights.I (G.p D x)
  have le (x) : f x ≤ 1 := indicator_le _
  have localBound (x : V) :
      (D' G D x)^2 ≤ Weights.Dc (G.p D x)^2 +
        2*(6/25)*(99/100)*(f x - T G D f x) +
        (6/25)^2 * (T G D f x ^ 2 - f x ^ 2) :=
    shift_point _ _ (T_unit h le x)
  have total := sum_le_sum (s:=univ) fun x _ => localBound x
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_sub_distrib (f:=fun x => T G D f x ^ 2)] at total
  have loss := (T_deficit h le).trans
    (div_le_div_of_nonneg_right (sum_deficit h) (Nat.cast_nonneg _))
  have units : 0 ≤ (Fintype.card V:ℝ) / D := by positivity
  rw [mul_div_assoc] at loss
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [total,T_contract h f,loss,units]

theorem front_upper (h : G.Critical D) (P Y : V → ℝ) :
    front G D P Y ≤ (∑ x, Weights.W (G.p D x)^2) +
      (∑ x, Weights.Dc (G.p D x)^2) + (6/(D:ℝ))*Fintype.card V := by
  rw [add_assoc]
  exact add_le_add (Uni.energy_cap _ _) ((Uni.energy_cap _ _).trans (shift h))

end
end V6.Asym
