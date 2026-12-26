import V6.AsPrimarySum
import V6.AsCrossCombine
import V6.AsSlack
import V6.AsThreshold

/-! Combined contribution of all roots to the two energies. The middle
and auxiliary terms share the same chosen destinations. -/
namespace V6.Asym
open Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {ε : ℝ}

theorem root_total (r : Conditions D M ε) (crit : G.Critical D)
    (c : ∀ x, Choice G D x ε) {h τ : V → V → V → ℝ}
    (rows : ∀ x ∈ roots G D, ∀ y ∈ G.N x, RowBound G D M x y (c x) (h x y) (τ x y))
    (out : ∀ x ∈ roots G D, ∀ y ∉ G.N x, τ x y = fun _ => 0) :
    ∃ P Y : V → ℝ, (∀ z, P z ≤ 2*T2 G D (FailWalk.loadWeight G D) z) ∧
      (∑ x ∈ roots G D, ell G D x * Weights.gain M (G.p D x) ((G.deg x:ℝ)/D) (c x).q) +
        (2*(∑ t, Weights.W (G.p D t)*Q G D t) -
          (11/40)^2*(∑ t, (T G D (R G D) t)^2) +
          Uni.energy (D' G D) (fun y => 6/25*N G D c y)) ≤
        front G D P Y +
          (12*(18*ε + 28/D + 8*M/D) + 22*(24*ε + 24*M/Real.log D))*Fintype.card V := by
  have hd : 20 ≤ D := (show 20 ≤ 20000 by norm_num).trans r.hd
  have hp : ∀ x ∈ roots G D, ∀ t, 0 ≤ failures G D h x t :=
    fun x hx => failure_pos hd (rows x hx)
  have sub : ∀ x ∈ roots G D, ∀ t,
      failures G D h x t + survivor G D (m G D c) τ x t ≤ Jx G D x t :=
    fun x hx => failure_total hd (rows x hx)
  have en : ∀ x ∈ roots G D, 0 ≤ rel G D M ε x :=
    fun x _ => add_nonneg (slack_nn G D M r.ep.le x) r.ep.le
  have pr : ∀ x ∈ roots G D, ∀ y t, 0 ≤ τ x y t ∧ τ x y t ≤ 1 := by
    intro x hx y t
    by_cases hy : y ∈ G.N x
    · exact (rows x hx y hy).valid t
    rw [out x hx y hy]
    exact ⟨le_rfl,zero_le_one⟩
  have size : ∀ x ∈ roots G D, ∀ y, T G D (τ x y) y ≤ (c x).q + rel G D M ε x := by
    intro x hx y
    by_cases hy : y ∈ G.N x
    · exact (rows x hx y hy).size
    rw [out x hx y hy,T_const,mul_zero,zero_div]
    exact add_nonneg (c x).bounds.1 (en x hx)
  refine ⟨P₀ G D M (failures G D h) (survivor G D (m G D c) τ),
    fun y => mix G D M c y + 6/25*N G D c y,
    P₀_bound M crit hp (survivor_nonneg hd c pr) sub,?_⟩
  have join := coupling M crit hd c r.ep.le r.eu hp pr size en sub
  have twice : (∑ t, 2*Weights.W (G.p D t)*Q G D t) =
      2*(∑ t, Weights.W (G.p D t)*Q G D t) := by
    rw [mul_sum]
    exact sum_congr rfl fun t _ => mul_assoc _ _ _
  rw [twice] at join
  have total := sum_le_sum (s:=roots G D) fun x hx =>
    root_grow crit hd r.ep.le r.eu c hx (rows x hx)
  rw [sum_add_distrib] at total
  refine (add_le_add total le_rfl).trans ?_
  rw [add_right_comm]
  exact add_le_add join (ell_error M crit hd r.ep.le)

end
end V6.Asym