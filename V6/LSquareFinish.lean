import V6.LowSquare
import V6.LowCoefBase

/-! Sum over all blanks at a root and then over the roots. This
finite-sum identity applies to both majorants in Lemma 3.5. -/
namespace V6.LowSquare
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {T : Finset V}
    {π : V → V → Color V D} {Λ : ℝ → ℝ}

def weight (G : Graph V) (D : ℕ) (x : V) := LowCoef.omg ((G.deg x : ℝ)/D)

theorem weighted_F (h : G.Critical D) (x t : V) :
    F G D (weight G D) x t = LowCoef.F ((G.deg x : ℝ)/D) ((G.deg t : ℝ)/D) := by
  have d : (0:ℝ) < D := by exact_mod_cast lt_of_lt_of_le (h.deg_pos x) (h.cap x)
  rw [LowCoef.F,div_div_div_cancel_right₀ d.ne']
  rfl

theorem weight_pos (h : G.Critical D) (x : V) (hx : 3 * G.deg x < D) :
    0 < weight G D x := by
  have d : (0:ℝ) < D := by exact_mod_cast lt_of_lt_of_le (h.deg_pos x) (h.cap x)
  have dr := div_pos (degpos h x) d
  have sm : (G.deg x : ℝ) / D < 1/3 := by
    rw [div_lt_iff₀ d]
    linarith only [show 3 * (G.deg x : ℝ) < D by exact_mod_cast hx]
  exact LowCoef.Range.opos ⟨dr,sm,dr,sm⟩

theorem aggregate [DecidableEq V] (h : G.Critical D) (p : Realizes G T π)
    (low : ∀ x ∈ T, 3 * G.deg x < D) (c : ℝ)
    (row : ∀ x ∈ T, ∀ y ∈ G.N x,
      g G D x +
        (∑ t ∈ T.erase x, 2 * LowCoef.F ((G.deg x:ℝ)/D) ((G.deg t:ℝ)/D) *
          count G (π x y) x y t) / ((G.deg x:ℝ)*f G D x) ≤ Λ ((G.deg x:ℝ)/D)) :
    ∑ z, (K₀ G T π c z)^2 ≤ c^2 * ∑ x ∈ T, f G D x * g G D x * Λ ((G.deg x:ℝ)/D) := by
  have wp : ∀ x ∈ T, 0 < weight G D x := fun x hx => weight_pos h x (low x hx)
  refine (square h p low wp c).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sum_le_sum
  intro x hx
  have dx := degpos h x
  have fx : 0 < f G D x := by unfold f; positivity
  have eq : f G D x * g G D x * Λ ((G.deg x:ℝ)/D) =
      g G D x / G.deg x * ∑ _y ∈ G.N x, f G D x * Λ ((G.deg x:ℝ)/D) := by
    rw [sum_const,nsmul_eq_mul,← show G.deg x = (G.N x).card from rfl]
    field_simp [dx.ne']
    ring
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (g_nonneg h (low x hx)) dx.le)
  apply sum_le_sum
  intro y hy
  have bd := mul_le_mul_of_nonneg_left (row x hx y hy) fx.le
  rw [mul_add] at bd
  simp_rw [weighted_F h]
  have simplify (v : ℝ) :
      f G D x * (v / ((G.deg x:ℝ)*f G D x)) = v / G.deg x := by
    field_simp [fx.ne',dx.ne']
    ring
  rw [simplify] at bd
  exact bd

end
end V6.LowSquare
