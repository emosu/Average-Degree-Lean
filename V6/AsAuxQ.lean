import V6.AsAuxBase

/-! The auxiliary endpoint square. Self-adjointness transfers both
steps to the test weight. The two-step loss of constants is explicit. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {G : Graph V} {D : ℕ} {x y z : V}
    {P : Color V D} {e : Fin D} {I : Finset (Fin D)} {ε : ℝ}

namespace Aux


theorem miss_two (h : G.Critical D) :
    (∑ x, (1 - T G D (T G D (fun _ => 1)) x)) ≤ (24/(D:ℝ))*Fintype.card V := by
  have step (f : V → ℝ) (u : ∀ x, f x ≤ 1) :
      (∑ x, f x) - (∑ x, T G D f x) ≤ (12*Fintype.card V:ℝ)/D := by
    rw [← sum_sub_distrib]
    exact (T_deficit h u).trans (div_le_div_of_nonneg_right (sum_deficit h) (Nat.cast_nonneg _))
  have a := step (fun _ => 1) (fun _ => le_rfl)
  have b := step (T G D (fun _ => 1)) (T_unit h (fun _ => le_rfl))
  rw [sum_sub_distrib]
  exact (le_of_eq (by ring : _ = ((∑ _x : V, (1:ℝ)) - ∑ x, T G D (fun _ => 1) x) +
      ((∑ x, T G D (fun _ => 1) x) - ∑ x, T G D (T G D (fun _ => 1)) x))).trans
    ((add_le_add a b).trans_eq (by ring))

private theorem transposed (G : Graph V) (D : ℕ) (f g : V → ℝ) :
    (∑ x, f x * T G D (T G D g) x) = ∑ x, g x * T G D (T G D f) x := by
  rw [T_adjoint,T_adjoint]
  exact sum_congr rfl fun x _ => mul_comm _ _

private theorem F_expanded (G : Graph V) (D : ℕ) (x : V) :
    T G D (T G D (auxF G D)) x =
    4*(11/40)*T G D (T G D (fun _ => 1)) x +
      (-(2*(11/40)))*T G D (T G D (fun t => Weights.W (G.p D t))) x +
      (11/40)^2*T G D (T G D (R G D)) x := by
  have eq : auxF G D = fun x =>
      4*(11/40)*(1:ℝ) + (-(2*(11/40)))*Weights.W (G.p D x) + (11/40)^2*R G D x := by
    funext t
    unfold auxF Weights.F Weights.W R
    ring
  rw [eq]
  simp only [T,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
 
theorem auxq (h : G.Critical D) :
    (∑ x, R G D x*(4*(11/40)-T G D (T G D (auxF G D)) x)) ≤
    2*(∑ x, Weights.W (G.p D x) * Q G D x) -
      (11/40)^2*(∑ x, T G D (R G D) x ^ 2) + (320/(D:ℝ))*Fintype.card V := by
  let U := T G D (T G D (fun _ => 1))
  let B := T G D (T G D (fun t => Weights.W (G.p D t)))
  let C := T G D (T G D (R G D))
  have one (x : V) :
      R G D x*(4*(11/40)-T G D (T G D (auxF G D)) x) ≤
        2*(11/40)*(R G D x * B x) - (11/40)^2*(R G D x * C x) + 13*(1-U x) := by
    rw [F_expanded]
    have pos := sub_nonneg.mpr (T_unit h (T_unit h (f:=fun _ => 1) (fun _ => le_rfl)) x)
    have n := mul_le_mul_of_nonneg_right (R_bounds G D x).2.2 pos
    unfold U B C
    linarith only [n,pos]
  have total := sum_le_sum (s:=univ) fun x _ => one x
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at total
  refine total.trans (add_le_add (le_of_eq ?_) ?_)
  · unfold B C
    rw [transposed G D (R G D) (fun t => Weights.W (G.p D t)),T_adjoint G D (R G D) (T G D (R G D))]
    simp only [Q,← T_twice,sq,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have b := mul_le_mul_of_nonneg_left (miss_two h) (by norm_num : (0:ℝ) ≤ 13)
  refine b.trans ?_
  rw [← mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Aux
end
end V6.Asym
