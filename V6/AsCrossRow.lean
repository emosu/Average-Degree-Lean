import V6.AsCrossEnergy
import V6.AsUpperT

/-! Cauchy's inequality on the remaining square, row by row. -/
namespace V6.Asym
open Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x t : V}


theorem middle_row {Y : Type} (X : Finset Y) (j m p : Y → ℝ) (R L : ℝ)
    (mp : ∀ x ∈ X, 0 ≤ m x) (ms : (∑ x ∈ X, m x) ≤ L)
    (pr : ∀ x ∈ X, 0 ≤ p x ∧ p x ≤ 1) :
    ((11/40)*R + ∑ x ∈ X, j x/2 * (m x * p x))^2 ≤
      (11/40)^2 * R^2 +
      ∑ x ∈ X, m x * (j x^2/4*L + 11/40*j x*R) * p x := by
  have sub := (sum_le_sum (s:=X) fun x hx =>
    mul_le_of_le_one_right (mp x hx) (pr x hx).2).trans ms
  have h := weightedM X (fun x => j x/2) (fun x => m x*p x) L
    (fun x hx => mul_nonneg (mp x hx) (pr x hx).1) sub
  rw [add_sq,mul_pow,add_assoc]
  apply add_le_add_left
  refine (add_le_add le_rfl h).trans_eq ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem T_flip (G : Graph V) (D : ℕ) (F : V → V → ℝ) :
    (∑ t, T G D (fun y => F y t) t) = ∑ y, T G D (F y) y := by
  simp only [T,Graph.N,sum_filter,← sum_div]
  rw [sum_comm]
  refine congrArg (· / (D:ℝ)) (sum_congr rfl fun y _ => sum_congr rfl fun t _ => ?_)
  by_cases h : G.adj y t
  · simp [h,G.symm h]
  simp [h,mt G.symm h]

theorem T_row_sum (G : Graph V) (D : ℕ) (X : Finset V) (F : V → V → ℝ)
    (c : V → ℝ) (t : V) :
    T G D (fun y => ∑ x ∈ X, c x * F x y) t = ∑ x ∈ X, c x * T G D (F x) t := by
  simp only [T,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm (s:=X)]

theorem T_constant_sum (G : Graph V) (D : ℕ) (X : Finset V) (F : V → V → ℝ)
    (c : V → ℝ) (r : ℝ) (t : V) :
    T G D (fun y => r + ∑ x ∈ X, c x * F x y) t =
      (G.deg t:ℝ)*r/D + ∑ x ∈ X, c x * T G D (F x) t := by
  rw [T_add,T_const]
  simp only [T,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm (s:=X)]

def middleTerm (G : Graph V) (D M : ℕ) (m : V → V → ℝ) (x y : V) :=
  m x y * (j G D M x ^ 2 / 4 * T G D (ell G D) y +
    11/40 * j G D M x * T G D (R G D) y)

def survivor (G : Graph V) (D : ℕ) (m : V → V → ℝ) (τ : V → V → V → ℝ) (x t : V) :=
  T G D (fun y => m x y * τ x y t) t

def innerRow (G : Graph V) (D M : ℕ) (m : V → V → ℝ) (τ : V → V → V → ℝ)
    (y t : V) :=
  11/40*T G D (R G D) y +
    ∑ x ∈ roots G D, j G D M x/2 * (m x y * τ x y t)

theorem row_eq (G : Graph V) (D M : ℕ) (m : V → V → ℝ) (τ : V → V → V → ℝ) (t : V) :
    E G D M (survivor G D m τ) t / 2 + Q G D t =
      T G D (fun y => innerRow G D M m τ y t) t := by
  unfold innerRow E survivor Q
  rw [T_add,T_smul,T_twice,add_comm,sum_div]
  rw [T_row_sum G D (roots G D) (fun x y => m x y * τ x y t)
    (fun x => j G D M x/2)]
  exact congrArg (fun b => 11/40*T2 G D (R G D) t + b) (sum_congr rfl fun _ _ => by ring)

end
end V6.Asym
