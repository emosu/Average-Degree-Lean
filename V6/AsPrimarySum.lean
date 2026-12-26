import V6.AsPrimaryGrow
import V6.AsPrimaryFlow
import V6.AsPrimaryRows

/-! The lower bound from all blanks at a single root, including the
debit for the remaining averaged square. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x : V}
  {ε δ t q : ℝ}

variable {c : ∀ x, Choice G D x ε} {h τ : V → V → V → ℝ}

theorem root_grow (crit : G.Critical D) (hd : 20 ≤ D)
    (ep : 0 ≤ ε) (eu : ε ≤ 1) (c : ∀ x, Choice G D x ε)
    (hx : x ∈ roots G D)
    (rows : ∀ y ∈ G.N x, RowBound G D M x y (c x) (h x y) (τ x y)) :
    ell G D x * Weights.gain M (G.p D x) ((G.deg x:ℝ)/D) (c x).q ≤
      (∑ t, (failures G D h x t * (2*v G D M x * Weights.W (G.p D t) -
        v G D M x^2 * DCount.T2 G D (load G D M x) t) +
        j G D M x * survivor G D (m G D c) τ x t * Weights.W (G.p D t))) +
      (∑ y, m G D c x y * (2*mu G D M x*D1 (G.p D y) -
        T G D (fun t => Weights.bx D (mu G D M x) (j G D M x) (c x).q (G.p D t)) y +
        j G D M x * T G D (fun t => Weights.ψ (G.p D t)) y)) -
      rel G D M ε x * 4 * ell G D x +
      ell G D x * (18*ε + 22*slack G D M ε x + 28/D + 8*M/D) := by
  have pr := rows_price crit ep eu c rows
  have grow := (c x).grow crit hd hx M ep
  dsimp only at grow
  have a := mul_le_mul_of_nonneg_left pr (ell_nonneg hd G x)
  have b := mul_le_mul_of_nonneg_left grow (ell_nonneg hd G x)
  rw [sum_add_distrib,failures_sum G D h x (fun t => 2*v G D M x * Weights.W (G.p D t) - v G D M x^2 * DCount.T2 G D (load G D M x) t),
    survivors_sum G D c τ x (j G D M x) (fun t => Weights.W (G.p D t)),m_sum,
    sum_add_distrib]
  unfold rel
  unfold gainRow at a
  simp only [div_eq_mul_inv] at a b ⊢
  linarith only [a,b]

end
end V6.Asym