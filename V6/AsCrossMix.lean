import V6.Mixed

/-! The pointwise cross-term bound in Section 6. -/
namespace V6.Asym
open Finset
noncomputable section
set_option maxHeartbeats 1600000

theorem cross_point {V : Type} (X : Finset V) (v j H E J : V → ℝ) (a : V → V → ℝ)
    (ρ Y : ℝ) (pos : ∀ x ∈ X, 0 < v x) (vp : ∀ x ∈ X, 2*ρ ≤ v x)
    (hp : ∀ x ∈ X, 0 ≤ H x) (ep : ∀ x ∈ X, 0 ≤ E x) (yp : 0 ≤ Y)
    (sub : ∀ x ∈ X, H x + E x ≤ J x)
    (pair : ∀ x ∈ X, ∀ t ∈ X, max (1 - (max (v t/v x-1) 0)^2) 0 ≤ a x t)
    (charge : ∀ x ∈ X, ∀ t ∈ X, j t ≤ v x * a x t) :
    let P := ∑ x ∈ X, v x * H x
    let U := ∑ x ∈ X, j x * E x
    P^2 + P*U + 2*P*(ρ*Y) ≤ ∑ x ∈ X, v x^2 * H x * ((∑ t ∈ X, a x t*J t) + Y) := by
  intro P U
  have f := mixed X v H a pos hp pair
  have p : 2*P*(ρ*Y) = P*(2*ρ*Y) := by ring
  rw [p,show P = _ from (rfl : P = ∑ x ∈ X, v x * H x),sum_mul,sum_mul]
  refine le_trans (add_le_add (add_le_add f le_rfl) le_rfl) ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have xp := pos x hx
  have xp' := mul_nonneg xp.le (hp x hx)
  have he : v x * H x * (2*ρ*Y) ≤ v x ^ 2 * H x * Y := by
    have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (vp x hx) yp) xp'
    exact c.trans_eq (by ring)
  rw [mul_add]
  refine add_le_add ?_ he
  dsimp only [U]
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun t ht => ?_
  have ap := (le_max_right _ _).trans (pair x hx t ht)
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (charge x hx t ht)
    (ep t ht)) xp'
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub t ht) ap)
    (mul_nonneg (sq_nonneg (v x)) (hp x hx))
  linarith only [h₁,h₂]

end
end V6.Asym
