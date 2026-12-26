import V6.Quadratics

/-! Appendix B.1. The constants are specialized before the estimates.
The comparison at fixed roots uses the stronger affine lower bound
1 - (155/48)t, where 0 < t = 1/(m-3) ≤ 1/10. -/
namespace V6.Weights
noncomputable section

set_option maxHeartbeats 2400000

def ξ (t : ℝ) : ℝ := 6/5 + 37/4*t
def η (t : ℝ) : ℝ := 6/5 - 79/42*t
def ζ (t : ℝ) : ℝ := 153/16*t
def R₀ (t : ℝ) : ℝ := 1 / ξ t
def B (t : ℝ) : ℝ := η t / ξ t
def ω (t : ℝ) : ℝ := 1 - ζ t / ξ t
def μf (t : ℝ) : ℝ := 1/2 - t
def vf : ℝ := 11/20

/-- The common constant in the intermediate-vertex estimate. -/
def K (μ j q : ℝ) : ℝ := μ^2 + j^2*q/4
def g (μ j q : ℝ) : ℝ :=
  max (K μ j q) (max ((12*K μ j q + 12/25*μ + 5*j/3)/13) (12/25*μ + (11/40*q+2/15)*j))

/-- The three tests of Section 8 in the paper's variables, with f real. -/
def PairTests (M r b w : ℝ) : Prop :=
  1/3 ≤ r ∧ 0 ≤ w ∧ w ≤ 1 ∧ 2/(M-2) ≤ b ∧ b ≤ 1 ∧ 2*b ≤ 3*w ∧
  ∀ f : ℝ, 0 ≤ f → f ≤ M →
    let y := f / M
    let W := (1-w)*y + (1+b)*(f*(f-1)/(M*(M-1)))
    r ≤ W + b*(1-y) ∧
    r ≤ W + (M-3)*(M-4)/(M*(M-1)) + (2/(M-1)-1)*y ∧
    (M-6 ≤ f → r ≤ W)

theorem pair_tests (M : ℝ) (hM : 11 ≤ M) :
    PairTests M (R₀ (1/(M-1))) (B (1/(M-1))) (ω (1/(M-1))) := by
  let t := 1/(M-1)
  have hp : 0 < M-1 := by linarith
  have hmp : 0 < M := by linarith
  have ht : 0 < t := one_div_pos.mpr hp
  have hu : t ≤ 1/10 := (div_le_iff₀ hp).mpr (by linarith)
  have hξ : 0 < ξ t := by unfold ξ; linarith
  have hη : 0 < η t := by unfold η; linarith
  have hζ : 0 ≤ ζ t := by unfold ζ; linarith
  change PairTests M (R₀ t) (B t) (ω t)
  unfold PairTests R₀ B ω
  refine ⟨(le_div_iff₀ hξ).mpr ?_, sub_nonneg.mpr ((div_le_iff₀ hξ).mpr ?_),
    sub_le_self _ (div_nonneg hζ hξ.le), ?_, (div_le_iff₀ hξ).mpr ?_, ?_, ?_⟩
  · unfold ξ; linarith
  · unfold ξ ζ; linarith
  · have h : 2/(M-2) ≤ 1/3 := (div_le_iff₀ (by linarith : 0 < M-2)).mpr (by linarith)
    exact h.trans ((le_div_iff₀ hξ).mpr (by unfold ξ η; linarith))
  · unfold ξ η; linarith
  · apply le_of_mul_le_mul_right _ hξ
    rw [mul_assoc, div_mul_cancel₀ _ hξ.ne', mul_assoc, sub_mul, div_mul_cancel₀ _ hξ.ne']
    unfold ξ η ζ
    linarith
  intro f _ _
  let u := f*t
  have hy : f/M = u/(1+t) := by
    dsimp [u, t]
    field_simp

  have hw : f*(f-1)/(M*(M-1)) = u*(u-t)/(1+t) := by
    dsimp [u, t]
    field_simp
    ring
  have hc : (M-3)*(M-4)/(M*(M-1)) = (1-2*t)*(1-3*t)/(1+t) := by
    dsimp [t]
    field_simp
    ring
  have h2 : 2/(M-1) = 2*t := by dsimp [t]; ring
  have hpos : 0 < 1+t := by linarith
  dsimp only
  rw [hy, hw, hc, h2]
  let W := (1 - (1-ζ t / ξ t))*(u/(1+t)) + (1+η t/ξ t)*(u*(u-t)/(1+t))
  let k := ξ t * (1+t)
  have hk : 0 < k := mul_pos hξ hpos
  have hW : W*k = ζ t*u + (ξ t+η t)*u*(u-t) := by
    dsimp [W, k]
    field_simp
    ring
  have hR : 1 / ξ t * k = 1+t := by dsimp [k]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hz : η t / ξ t * (1-u/(1+t)) * k = η t*(1+t-u) := by
      dsimp [k]
      field_simp

    apply le_of_mul_le_mul_right _ hk
    rw [hR, add_mul, hW, hz]
    unfold ξ η ζ
    linarith only [pairQ0 t u ht.le hu]
  · have hz : (1-2*t)*(1-3*t)/(1+t)*k = ξ t*(1-2*t)*(1-3*t) := by
      dsimp [k]
      field_simp
      ring
    have hz' : (2*t-1)*(u/(1+t))*k = ξ t*(2*t-1)*u := by
      dsimp [k]
      field_simp
      ring
    apply le_of_mul_le_mul_right _ hk
    rw [hR, add_mul, add_mul, hW, hz, hz']
    unfold ξ η ζ
    linarith only [pairQ1 t u ht.le hu]
  · intro hf
    have hlow : 1 - 5*t ≤ u := by
      have hh : (M-1)*t = 1 := by dsimp [t]; field_simp
      dsimp [u]
      linarith only [hh, mul_le_mul_of_nonneg_right hf ht.le]
    have hlow' : 1/2 ≤ u := by linarith
    have hsum : 11/5 ≤ ζ t + (ξ t + η t)*(u-t) := by
      have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_right hlow t)
        (add_nonneg hξ.le hη.le)
      unfold ξ η ζ at *
      linarith only [h₁, ht, hu, mul_nonneg ht.le (sub_nonneg.mpr hu)]
    have hmain := mul_le_mul hlow' hsum (by norm_num) (by linarith)
    apply le_of_mul_le_mul_right _ hk
    rw [hR, hW]
    unfold ξ η ζ at hmain ⊢
    linarith only [hmain, hu]

def U (t : ℝ) : ℝ := 4*vf - vf^2*(1/6*(3-1/6)+ξ t+ζ t)
def Φf (t q : ℝ) : ℝ := U t*(1-q) - vf^2*η t
def Af (t q : ℝ) : ℝ := Φf t q + 2*vf*q^2 + 2*(99/100)*μf t*q -
  max (2*K (μf t) vf q/3) (q*g (μf t) vf q + 2*(1/20)*μf t)

theorem fixed_phi (t q : ℝ) (ht : 0 ≤ t) :
    Φf t q = 4*vf*(1-q) -
    vf^2*((1/6*(3-1/6)+(2-ω t)/R₀ t)*(1-q) + B t/R₀ t) := by
  have hξ : 0 < ξ t := by unfold ξ; linarith
  unfold Φf U ω R₀ B
  field_simp
  ring

theorem fixed_sign (t : ℝ) (ht : t ≤ 1/10) :
    2/5 ≤ μf t ∧ 2*vf ≤ U t := by
  unfold μf U vf ξ ζ
  constructor <;> linarith

theorem fixed_gain (t q : ℝ) (hl : 0 ≤ t) (hh : t ≤ 1/10) :
    1 - 155/48*t ≤ Af t q := by
  unfold Af
  rw [le_sub_comm, max_le_iff]
  constructor
  · unfold Φf U ξ η ζ μf vf K
    linarith only [fixedQ0 t q hl hh]
  unfold g
  rcases max_choice (K (μf t) vf q) (max ((12*K (μf t) vf q + 12/25*μf t +
      5*vf/3)/13) (12/25*μf t + (11/40*q+2/15)*vf)) with h | h
  · rw [h]
    unfold Φf U ξ η ζ μf vf K
    linarith only [fixedQ1 t q hl hh]
  · rw [h]
    rcases max_choice ((12*K (μf t) vf q + 12/25*μf t + 5*vf/3)/13)
        (12/25*μf t + (11/40*q+2/15)*vf) with h' | h'
    · rw [h']
      unfold Φf U ξ η ζ μf vf K
      linarith only [fixedQ2 t q hl hh]
    · rw [h']
      unfold Φf U ξ η ζ μf vf
      linarith only [fixedQ3 t q hl hh]

end
end V6.Weights
