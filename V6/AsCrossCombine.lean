import V6.AsCrossMixStep

/-! The two energy contributions after accounting for all chosen paths
and their shared terms. No estimate for marks is used in this step. -/
namespace V6.Asym
open Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x t : V}

variable {ε : ℝ} {H : V → V → ℝ} {τ : V → V → V → ℝ} {e : V → ℝ}

theorem middle_choice (M : ℕ) (h : G.Critical D) (hd : 20 ≤ D)
    (c : ∀ x, Choice G D x ε) (ep : 0 ≤ ε) (eu : ε ≤ 1)
    (pr : ∀ x ∈ roots G D, ∀ y t, 0 ≤ τ x y t ∧ τ x y t ≤ 1)
    (size : ∀ x ∈ roots G D, ∀ y, T G D (τ x y) y ≤ (c x).q + e x)
    (en : ∀ x ∈ roots G D, 0 ≤ e x) :
    (∑ t, (E G D M (survivor G D (m G D c) τ) t / 2 + Q G D t)^2) ≤
      (11/40)^2 * (∑ y, (T G D (R G D) y)^2) +
      ∑ x ∈ roots G D, ((∑ y, rootCharge G D M c x y) + e x * 4 * ell G D x) := by
  have b := middle M h hd (fun x _ => m_nonneg hd c x) (m_mass hd c) pr size en
  refine b.trans (add_le_add le_rfl (sum_le_sum fun x hx => add_le_add le_rfl ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (m_T h hd c ep eu x) (en x hx)

set_option maxHeartbeats 2600000 in
theorem coupling (M : ℕ) (h : G.Critical D) (hd : 20 ≤ D)
    (c : ∀ x, Choice G D x ε) (ep : 0 ≤ ε) (eu : ε ≤ 1)
    (hp : ∀ x ∈ roots G D, ∀ t, 0 ≤ H x t)
    (pr : ∀ x ∈ roots G D, ∀ y t, 0 ≤ τ x y t ∧ τ x y t ≤ 1)
    (size : ∀ x ∈ roots G D, ∀ y, T G D (τ x y) y ≤ (c x).q + e x)
    (en : ∀ x ∈ roots G D, 0 ≤ e x)
    (sub : ∀ x ∈ roots G D, ∀ t, H x t + survivor G D (m G D c) τ x t ≤ Jx G D x t) :
    (∑ x ∈ roots G D, ((∑ t, (H x t * (2*v G D M x * Weights.W (G.p D t) -
      v G D M x^2 * T2 G D (load G D M x) t) +
      j G D M x * survivor G D (m G D c) τ x t * Weights.W (G.p D t))) +
      (∑ y, m G D c x y * (2*mu G D M x*D1 (G.p D y) -
      T G D (fun t => Weights.bx D (mu G D M x) (j G D M x) (c x).q (G.p D t)) y +
      j G D M x * T G D (fun t => Weights.ψ (G.p D t)) y)) -
      e x * 4 * ell G D x)) +
      ((∑ t, 2 * Weights.W (G.p D t) * Q G D t) -
        (11/40)^2 * (∑ t, (T G D (R G D) t)^2) +
        Uni.energy (D' G D) (fun y => 6/25*N G D c y)) ≤
      Uni.energy (fun t => Weights.W (G.p D t)) (P₀ G D M H (survivor G D (m G D c) τ)) +
        Uni.energy (D' G D) (fun y => mix G D M c y + 6/25*N G D c y) := by
  have ends := energy_cross M h hp (survivor_nonneg hd c pr) sub
    (fun t => Weights.W (G.p D t))
  have mid := middle_choice M h hd c ep eu pr size en
  have intm := intermediate M h hd c
  unfold rootCredit at intm
  simp only [sum_sub_distrib,sum_add_distrib] at ends mid intm ⊢
  linarith only [ends,mid,intm]

end
end V6.Asym
