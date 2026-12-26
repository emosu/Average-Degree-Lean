import V6.LowTail
import V6.MarkRows
import V6.Low
import Mathlib.Data.Real.Sqrt

/-! Matching the two coefficient formulas used later in the weight proofs. -/
namespace V6.LowTail
noncomputable section
variable {r d Δ : ℝ}

theorem L_uniform (hs : r < 1/3) (he : r = d/Δ) (hp : 0 < Δ) :
    L r Δ = Uniform.L r (1/(Δ-d)) := by
  have ht : d < Δ := by
    have hn : d/Δ < 1 := by linarith
    simpa using (div_lt_iff₀ hp).mp hn
  have hn := sub_pos.mpr ht
  have eq : 40/Δ = 40*((1-r)*(1/(Δ-d))) := by
    rw [he]
    field_simp
    ring
  unfold L Uniform.L a
  rw [eq]

theorem Lstar_weights (r : ℝ) : Lstar r = Weights.Lstar r := rfl

theorem large_sqrt (hr : 0 < r) (hs : r < 1/3) (hd : 2 ≤ d) (he : r = d/Δ) :
    g₀ r + c + (5-2*c)/d ≤ Weights.Lstar r + 24/Real.sqrt Δ := by
  have hp : 0 < Δ := by
    by_contra hn
    have t := div_nonpos_of_nonneg_of_nonpos (show 0 ≤ d by linarith) (le_of_not_gt hn)
    linarith
  have h₁ : d/Δ < 1 := by linarith
  have h₂ := (div_lt_iff₀ hp).mp h₁
  have t : 0 ≤ Δ*(Δ-1) := mul_nonneg hp.le (by linarith)
  have s : Real.sqrt Δ ≤ Δ := (Real.sqrt_le_iff).mpr ⟨hp.le,by linarith⟩
  exact (large_bound hr hs hd he).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hp) s))

end
end V6.LowTail
