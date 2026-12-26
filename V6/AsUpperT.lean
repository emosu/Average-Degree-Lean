import V6.AsUpperBase

/-! Cauchy's inequality for one row and contraction on the whole graph. -/
namespace V6.Asym
open Graph Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {G : Graph V} {D M : ℕ} {x : V}


theorem T_mass (G : Graph V) (D : ℕ) (f : V → ℝ) :
    (∑ x, T G D f x) = ∑ x, ((G.deg x:ℝ)/D) * f x := by
  simpa only [one_mul,T_const,mul_one] using (T_adjoint G D (fun _ => 1) f)

theorem T_mass_le (h : G.Critical D) {f : V → ℝ} (p : ∀ x, 0 ≤ f x) :
    (∑ x, T G D f x) ≤ ∑ x, f x := by
  rw [T_mass]
  refine sum_le_sum fun x _ => mul_le_of_le_one_left (p x) ?_
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  exact (div_le_one dp).mpr (Nat.cast_le.mpr (h.cap x))

theorem T_unit (h : G.Critical D) {f : V → ℝ} (up : ∀ x, f x ≤ 1) (x : V) :
    T G D f x ≤ 1 := by
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  refine (T_mono G D up x).trans ?_
  rw [T_const,mul_one,div_le_one dp]
  exact Nat.cast_le.mpr (h.cap x)

theorem T_square (h : G.Critical D) (f : V → ℝ) (x : V) :
    T G D f x ^ 2 ≤ T G D (fun y => f y ^ 2) x := by
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  let b := T G D f x
  have eq : (∑ y ∈ G.N x, f y) = b * D := by unfold b T; rw [div_mul_cancel₀ _ dp.ne']
  have nn := sum_nonneg (s:=G.N x) (fun y _ => sq_nonneg (f y - b))
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,
    ← mul_sum,eq] at nn
  have bound := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap x)) (sq_nonneg b)
  change b^2 ≤ _ / (D:ℝ)
  rw [le_div_iff₀ dp]
  unfold deg at bound
  linarith only [nn,bound]

theorem T_contract (h : G.Critical D) (f : V → ℝ) :
    (∑ x, T G D f x ^ 2) ≤ ∑ x, f x ^ 2 :=
  (sum_le_sum (s:=univ) fun x _ => T_square h f x).trans
    (T_mass_le (f:=fun y => f y^2) h (fun y => sq_nonneg (f y)))

theorem T_deficit (h : G.Critical D) {f : V → ℝ} (up : ∀ x, f x ≤ 1) :
    (∑ x, (f x - T G D f x)) ≤ (∑ x, (G.p D x:ℝ))/D := by
  rw [sum_sub_distrib,T_mass,← sum_sub_distrib,sum_div]
  apply sum_le_sum
  intro x _
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  have rate : (1:ℝ) - (G.deg x:ℝ)/D = (G.p D x:ℝ)/D := by
    rw [Graph.p,Nat.cast_sub (h.cap x),sub_div,div_self dp.ne']
  rw [← one_mul (f x),← mul_assoc, mul_one,← sub_mul,rate]
  exact mul_le_of_le_one_right (by positivity) (up x)

end
end V6.Asym
