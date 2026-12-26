import V6.UniWBlank

/-! The failure contribution to the second energy in Theorem 1. -/
namespace V6.Uni
open Color Graph Graph.Chain Finset DCount DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z t w : V}

namespace Failure

theorem per_root (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D)
    (hx : x ∈ roots G D U) :
    gainW r x ≤ ∑ z, score G D U x z * mass r x z := by
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have p := sum_le_sum (s := G.N x) (fun _ hy => per_blank h hd r hx hy)
  rw [← mul_sum,sum_comm] at p
  let c := Uniform.ell D (G.p D x) / (D:ℝ)^2
  have cp : 0 ≤ c := div_nonneg (ell_bounds hd _).1 (sq_nonneg _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left p cp).trans_eq ?_)
  · apply le_of_eq
    change Uniform.ell D (G.p D x) * ((∑ y ∈ G.N x, reward r x y)/(G.deg x:ℝ)) = _
    unfold c
    have dg : 0 < (G.deg x:ℝ) := Nat.cast_pos.mpr (h.deg_pos x)
    field_simp
    ring
  · rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← mul_sum,mass]
    unfold c
    ring

theorem gain_roots (hd : 36 ≤ D) (r : Data G D) (U : Finset V) :
    (∑ x ∈ U, gainW r x) = ∑ x ∈ roots G D U, gainW r x := by
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx ng
  have low : G.p D x ≤ 11 := by
    have n : ¬ 12 ≤ G.p D x := fun k => ng (mem_filter.mpr ⟨hx,k⟩)
    omega
  have eq := (ell_bounds hd (G.p D x)).2.2
  rw [Nat.sub_eq_zero_of_le low,Nat.cast_zero] at eq
  have zero := le_antisymm eq (ell_bounds hd _).1
  simp only [gainW,zero,zero_mul]

theorem at_terminal (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D)
    (U : Finset V) (z : V) :
    (∑ x ∈ roots G D U, score G D U x z * mass r x z) ≤
      2 * W G D U z * total r U z - total r U z ^ 2 := by
  refine le_trans ?_ (sub_le_sub_left (square h hd r U z) _)
  rw [total,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun x _ => le_of_eq (by unfold score; ring)

end Failure

/-- Equation (failureinner) and the pointwise domination used at marks. -/
theorem w_bound (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D) (U : Finset V) :
    ∃ P : V → ℝ, (∑ x ∈ U, gainW r x) ≤ energy (W G D U) P ∧
      ∀ z, P z ≤ 11/12 * J G D U z := by
  refine ⟨Failure.total r U,?_,Failure.total_le h hd r U⟩
  rw [Failure.gain_roots hd]
  refine (sum_le_sum fun _ hx => Failure.per_root h hd r hx).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun z _ => Failure.at_terminal h hd r U z

end
end V6.Uni