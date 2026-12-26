import V6.UniBase

/-! The common mark identity. The square estimate is used after expanding
the cross term as the average over the actual missing-color spaces. -/
namespace V6.Uni
open Color Graph Graph.Chain Finset DCount LowSquare Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U T : Finset V}
  {x y z : V} {π : V → V → Color V D} {B : Color V D}

def markAvg (B : Color V D) (x y : V) (A : V → ℝ) : ℝ :=
  mean (fun Q : Space B x y => ∑ z ∈ Q.val.marks x y, A z) / (B.missing x).card

theorem markAvg_eq (h : G.Critical D) (b : Frame G B x y) (A : V → ℝ) :
    f G D x * markAvg B x y A = ∑ z, prob B x y z * A z := by
  have pos : 0 < f G D x := by unfold f; positivity
  have eq : ((B.missing x).card:ℝ) = f G D x := by
    rw [missing_card_start b.B.empty ((b.deg x).le.trans (h.cap x)),b.deg]
    rfl
  rw [markAvg,eq,mul_div_cancel₀ _ pos.ne',weighted]

theorem column_avg (h : G.Critical D) (p : Realizes G T π) (hx : x ∈ T)
    (A : V → ℝ) :
    ∑ z, column G π x z * A z =
      f G D x * ∑ y ∈ G.N x, markAvg (π x y) x y A := by
  unfold column
  simp_rw [sum_mul]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun y hy => (markAvg_eq h (p x hx y hy) A).symm

theorem mark_cross (h : G.Critical D) (p : Realizes G T π) (A : V → ℝ) (c : ℝ) :
    ∑ z, 2*A z*K₀ G T π c z =
      ∑ x ∈ T, f G D x * g G D x *
        (2*c * av G x (fun y => markAvg (π x y) x y A)) := by
  have eq (z) : 2*A z*K₀ G T π c z =
      ∑ x ∈ T, 2*c*(g G D x/G.deg x)*(column G π x z*A z) := by
    rw [K₀,← mul_assoc,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← mul_sum,column_avg h p hx,av]
  ring

/-- Equation (markcommon), valid for any square majorant. -/
theorem markcommon (h : G.Critical D) (p : Realizes G T π) (A : V → ℝ)
    (c : ℝ) (Λ : V → ℝ)
    (square : ∑ z, (K₀ G T π c z)^2 ≤ c^2 * ∑ x ∈ T, f G D x * g G D x * Λ x) :
    (∑ x ∈ T, f G D x * g G D x *
      (2*c*av G x (fun y => markAvg (π x y) x y A) - c^2*Λ x)) ≤ energy A (K₀ G T π c) := by
  rw [energy,sum_sub_distrib,mark_cross h p]
  apply le_trans _ (sub_le_sub_left square _)
  rw [mul_sum,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun _ _ => by ring)

theorem markcommon_row (h : G.Critical D) (p : Realizes G T π) (A : V → ℝ)
    (c : ℝ) (Λ : V → ℝ)
    (square : ∑ z, (K₀ G T π c z)^2 ≤ c^2 * ∑ x ∈ T, f G D x * g G D x * Λ x) :
    (∑ x ∈ T, f G D x * g G D x / G.deg x *
      ∑ y ∈ G.N x, (2*c*markAvg (π x y) x y A - c^2*Λ x)) ≤ energy A (K₀ G T π c) := by
  refine le_trans (le_of_eq ?_) (markcommon h p A c Λ square)
  apply sum_congr rfl
  intro x hx
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,av,
    ← show G.deg x = (G.N x).card from rfl]
  field_simp [(degpos h x).ne']

end
end V6.Uni
