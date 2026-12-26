import V6.AsBlankBase
import V6.AsCrossFlow

/-! Each blank contributes its failures and its surviving chosen paths.
The outer sum over intermediate vertices is restricted to neighbors of x. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x : V}
  {ε δ t q : ℝ}

variable {c : ∀ x, Choice G D x ε} {h τ : V → V → V → ℝ}

def failures (G : Graph V) (D : ℕ) (h : V → V → V → ℝ) (x t : V) :=
  T G D (fun y => if y ∈ G.N x then ell G D x / D * h x y t else 0) t

theorem failure_pos (hd : 20 ≤ D)
    (rows : ∀ y ∈ G.N x, RowBound G D M x y (c x) (h x y) (τ x y)) (t : V) :
    0 ≤ failures G D h x t := by
  refine div_nonneg (sum_nonneg fun y _ => ?_) (Nat.cast_nonneg _)
  split
  · next hy => exact mul_nonneg (div_nonneg (ell_nonneg hd G x) (Nat.cast_nonneg _)) ((rows y hy).pos t)
  exact le_rfl

theorem failure_total (hd : 20 ≤ D)
    (rows : ∀ y ∈ G.N x, RowBound G D M x y (c x) (h x y) (τ x y)) (t : V) :
    failures G D h x t + survivor G D (m G D c) τ x t ≤ Jx G D x t := by
  rw [failures,survivor,← T_add,Jx,← T_twice]
  refine T_mono _ _ (fun y => ?_) t
  have flip : x ∈ G.N y ↔ y ∈ G.N x :=
    ⟨fun a => mem_N.mpr (G.symm (mem_N.mp a)),fun a => mem_N.mpr (G.symm (mem_N.mp a))⟩
  rw [T,sum_ite_eq',m]
  by_cases hy : y ∈ G.N x
  · rw [if_pos hy,if_pos (flip.mpr hy)]
    have a := rows y hy
    have cost := mul_le_mul_of_nonneg_left (a.total t)
      (div_nonneg (ell_nonneg hd G x) (Nat.cast_nonneg (α:=ℝ) D))
    rw [mul_add,mul_one] at cost
    split
    · exact cost
    rw [zero_mul,add_zero]
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg (ell_nonneg hd G x) (Nat.cast_nonneg _)) (a.valid t).1)) cost
  rw [if_neg hy,if_neg (mt flip.mp hy),if_neg (fun m => hy ((c x).sub m)),zero_mul,add_zero,zero_div]

theorem T_exchange (G : Graph V) (D : ℕ) (F : V → V → ℝ) (W : V → ℝ) :
    (∑ t, T G D (fun y => F y t) t * W t) = ∑ y, T G D (fun t => F y t * W t) y := by
  rw [← T_flip G D (fun y t => F y t * W t)]
  simp only [T,← sum_mul,div_mul_eq_mul_div]

theorem failures_sum (G : Graph V) (D : ℕ) (h : V → V → V → ℝ) (x : V) (W : V → ℝ) :
    (∑ t, failures G D h x t * W t) =
      ell G D x * ((∑ y ∈ G.N x, T G D (fun t => h x y t * W t) y)/D) := by
  unfold failures
  rw [T_exchange G D (fun y t => if y ∈ G.N x then ell G D x / D * h x y t else 0) W]
  have row (y : V) : T G D (fun t =>
      (if y ∈ G.N x then ell G D x / D * h x y t else 0) * W t) y =
      if y ∈ G.N x then ell G D x / D * T G D (fun t => h x y t * W t) y else 0 := by
    by_cases hy : y ∈ G.N x
    · simp only [if_pos hy,mul_assoc,T_smul]
    simp [hy,T]
  simp_rw [row]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,div_mul_eq_mul_div,mul_div_assoc]

theorem survivors_sum (G : Graph V) (D : ℕ) (c : ∀ x, Choice G D x ε)
    (τ : V → V → V → ℝ) (x : V) (r : ℝ) (W : V → ℝ) :
    (∑ t, r * survivor G D (m G D c) τ x t * W t) =
      ell G D x * ((∑ y ∈ (c x).X, r * T G D (fun t => τ x y t * W t) y)/D) := by
  simp only [survivor,mul_assoc r,← mul_sum]
  rw [T_exchange G D (fun y t => m G D c x y * τ x y t) W]
  simp only [mul_assoc,T_smul]
  rw [m_sum]
  ring

end
end V6.Asym