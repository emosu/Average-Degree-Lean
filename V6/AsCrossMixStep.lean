import V6.AsCrossFlow

/-! Combining the intermediate-vertex square with the penalties for surviving walks. -/
namespace V6.Asym
open Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x t : V}

variable {ε : ℝ} {H : V → V → ℝ} {τ : V → V → V → ℝ} {e : V → ℝ}

def rootCredit (G : Graph V) (D M : ℕ) (c : ∀ x, Choice G D x ε) (x y : V) :=
  m G D c x y * (2*mu G D M x*D1 (G.p D y) -
      T G D (fun t => Weights.bx D (mu G D M x) (j G D M x) (c x).q (G.p D t)) y +
      j G D M x * T G D (fun t => Weights.ψ (G.p D t)) y)
def rootCharge (G : Graph V) (D M : ℕ) (c : ∀ x, Choice G D x ε) (x y : V) :=
  m G D c x y * (j G D M x^2/4*(c x).q*T G D (ell G D) y +
      11/40*j G D M x*(c x).q*T G D (R G D) y)

theorem root_rewrite (G : Graph V) (D M : ℕ) (c : ∀ x, Choice G D x ε) (x y : V) :
    rootCredit G D M c x y + rootCharge G D M c x y =
      2 * (D' G D y - 6/25 * T G D (R G D) y) * (mu G D M x * m G D c x y) -
      T G D (ell G D) y * (mu G D M x^2 * m G D c x y) := by
  unfold rootCredit rootCharge D' Weights.bx
  simp only [T_add,T_smul,Weights.K]
  unfold T ell R
  ring

theorem intermediate_point (M : ℕ) (h : G.Critical D) (hd : 20 ≤ D)
    (c : ∀ x, Choice G D x ε) (y : V) :
    (∑ x ∈ roots G D, (rootCredit G D M c x y + rootCharge G D M c x y)) +
      (2 * D' G D y * (6/25 * N G D c y) - (6/25 * N G D c y)^2) ≤
    2 * D' G D y * (mix G D M c y + 6/25*N G D c y) -
      (mix G D M c y + 6/25*N G D c y)^2 := by
  simp_rw [root_rewrite]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mix]
  have ms := mix_square M hd c y
  have ns := mul_le_mul_of_nonneg_right (N_le h c y) (mix_nonneg M h hd c y)
  linarith only [ms,ns]

theorem intermediate (M : ℕ) (h : G.Critical D) (hd : 20 ≤ D)
    (c : ∀ x, Choice G D x ε) :
    (∑ x ∈ roots G D, ((∑ y, rootCredit G D M c x y) + (∑ y, rootCharge G D M c x y))) +
      Uni.energy (D' G D) (fun y => 6/25*N G D c y) ≤
    Uni.energy (D' G D) (fun y => mix G D M c y + 6/25*N G D c y) := by
  have s := sum_le_sum (s:=univ) fun y _ => intermediate_point M h hd c y
  rw [sum_add_distrib,sum_comm (s:=univ) (t:=roots G D)] at s
  simp only [sum_add_distrib] at s ⊢
  exact s

end
end V6.Asym
