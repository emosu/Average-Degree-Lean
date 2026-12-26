import V6.AsCrossMiddle
import V6.AsAuxBase
import V6.AsPrimaryBase

/-! Splitting the root weight across the chosen destinations. -/
namespace V6.Asym
open Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x t : V}

variable {ε : ℝ} {H : V → V → ℝ} {τ : V → V → V → ℝ} {e : V → ℝ}

def m (G : Graph V) (D : ℕ) (c : ∀ x, Choice G D x ε) (x y : V) :=
  if y ∈ (c x).X then ell G D x / D else 0

def mix (G : Graph V) (D M : ℕ) (c : ∀ x, Choice G D x ε) (y : V) :=
  ∑ x ∈ roots G D, mu G D M x * m G D c x y

theorem m_nonneg (hd : 20 ≤ D) (c : ∀ x, Choice G D x ε) (x y : V) :
    0 ≤ m G D c x y :=
  ite_nonneg (div_nonneg (ell_nonneg hd _ _) (Nat.cast_nonneg _)) le_rfl

theorem m_sum (G : Graph V) (D : ℕ) (c : ∀ x, Choice G D x ε) (x : V) (f : V → ℝ) :
    (∑ y, m G D c x y * f y) = ell G D x * ((∑ y ∈ (c x).X, f y)/D) := by
  simp only [m,ite_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,div_mul_eq_mul_div,mul_div_assoc]

theorem m_mass (hd : 20 ≤ D) (c : ∀ x, Choice G D x ε) (y : V) :
    (∑ x ∈ roots G D, m G D c x y) ≤ T G D (ell G D) y := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => m_nonneg hd c x y)).trans ?_
  rw [T,sum_div,Graph.N,sum_filter]
  refine sum_le_sum fun x _ => ?_
  unfold m
  by_cases hy : y ∈ (c x).X
  · rw [if_pos hy,if_pos (G.symm (Graph.mem_N.mp ((c x).sub hy)))]
  rw [if_neg hy]
  exact ite_nonneg (div_nonneg (ell_nonneg hd _ _) (Nat.cast_nonneg _)) le_rfl

theorem m_T (h : G.Critical D) (hd : 20 ≤ D) (c : ∀ x, Choice G D x ε)
    (ep : 0 ≤ ε) (eu : ε ≤ 1) (x : V) :
    (∑ y, m G D c x y * T G D (Joint.L₀ G D) y) ≤ 4 * ell G D x := by
  rw [m_sum,mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left ((c x).T_L₀ h ep eu) (ell_nonneg hd _ _)

theorem survivor_nonneg (hd : 20 ≤ D) (c : ∀ x, Choice G D x ε)
    (pr : ∀ x ∈ roots G D, ∀ y t, 0 ≤ τ x y t ∧ τ x y t ≤ 1)
    (x : V) (hx : x ∈ roots G D) (t : V) : 0 ≤ survivor G D (m G D c) τ x t :=
  div_nonneg (sum_nonneg fun y _ => mul_nonneg (m_nonneg hd c x y) (pr x hx y t).1)
    (Nat.cast_nonneg _)

theorem mix_nonneg (M : ℕ) (h : G.Critical D) (hd : 20 ≤ D)
    (c : ∀ x, Choice G D x ε) (y : V) : 0 ≤ mix G D M c y :=
  sum_nonneg fun x hx => mul_nonneg (le_trans (by norm_num) (ranges h hx M).2.2.2.2.1)
    (m_nonneg hd c x y)

theorem mix_square (M : ℕ) (hd : 20 ≤ D) (c : ∀ x, Choice G D x ε) (y : V) :
    mix G D M c y ^ 2 ≤ T G D (ell G D) y *
      ∑ x ∈ roots G D, mu G D M x ^ 2 * m G D c x y :=
  weightedM _ (mu G D M) (fun x => m G D c x y) _ (fun x _ => m_nonneg hd c x y) (m_mass hd c y)

end
end V6.Asym
