import V6.Fixed

/-! Appendix B.2. The contribution of an unbounded root. -/
namespace V6.Weights
noncomputable section
set_option maxHeartbeats 1600000

def c (s : ℝ) : ℝ := 4*s/(11+3*s)
def bv (v : ℝ) : ℝ := max (4/15*v) (v^2/4)
def Φ (s u v q : ℝ) : ℝ := 4*v*(1-q) - v^2*s*(1+(u+1+c s)*(1-q)) - bv v*(s-q)
def A (s u v j μ q : ℝ) : ℝ :=
  s*Φ s u v q + 2*j*q^2 + (2*(99/100)*μ - K μ j q*u)*q -
  s*max (2*K μ j q/3) (q*g μ j q + 2*(1/20)*μ)

def Admissible (s u v j μ : ℝ) : Prop :=
  vf ≤ v ∧ v ≤ 2 ∧ 0 < j ∧ j ≤ vf ∧ 2/5 ≤ μ ∧ μ ≤ 1 ∧
  u * max (j/vf) (1-(v/vf-1)^2) ≤ 1/6 ∧
  2*j ≤ 4*v - v^2*s*(u+1+c s) - bv v

def C₁ (s ν : ℝ) := 4*ν - ν^2*(2-s+1/24+s/4)
def R₁ (s ν : ℝ) := max (4/15*ν*s) (ν^2/4)
def Row (s ν j δ q : ℝ) : Prop :=
  let D := C₁ s ν - ν^2 - R₁ s ν - 1
  let P := 4/15*ν+2*(99/100)*(4/5)-C₁ s ν-16/25
  0 ≤ D - s*(2*(16/25)/3+δ) + (P+16/25*s-j^2/4+δ)*q + 2*j*q^2 ∧
  0 ≤ D - s*(2*(1/20)*(4/5)+2/9) + (P-s*j/10+2/9)*q + (2*j-j^2/4)*q^2

private theorem first_row (s q : ℝ) (hl : 1/3 ≤ s) (hh : s ≤ 5/8) :
    Row s (3/5) (11/30*s) (1/10) q := by
  unfold Row C₁ R₁
  dsimp only
  rcases max_choice (4/15*(3/5)*s) ((3/5)^2/4) with h | h <;> rw [h] <;> constructor
  · linarith only [tailQ001 s q hl hh]
  · linarith only [tailQ011 s q hl hh]
  · linarith only [tailQ000 s q hl hh]
  · linarith only [tailQ010 s q hl hh]

private theorem second_row (s q : ℝ) (hl : 5/8 ≤ s) (hh : s ≤ 1) :
    Row s (2/3) (33/40*s-11/40) 0 q := by
  unfold Row C₁ R₁
  dsimp only
  rcases max_choice (4/15*(2/3)*s) ((2/3)^2/4) with h | h <;> rw [h] <;> constructor
  · linarith only [tailQ101 s q hl hh]
  · linarith only [tailQ111 s q hl hh]
  · linarith only [tailQ100 s q hl hh]
  · linarith only [tailQ110 s q hl hh]

theorem c_bounds (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ c s ∧ c s ≤ s ∧ c s ≤ 1/24+s/4 := by
  have hp : 0 < 11+3*s := by linarith
  unfold c
  refine ⟨div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · linarith [sq_nonneg s]
  · linarith [sq_nonneg (s-3/4)]

private theorem scale_bv (s ν : ℝ) (hs : 0 < s) :
    s^2 * bv (ν/s) = R₁ s ν := by
  unfold bv R₁
  rw [mul_max_of_nonneg _ _ (sq_nonneg s)]
  congr 1 <;> field_simp <;> ring

private theorem phi_bound (s ν q : ℝ) (hs : 0 < s) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    C₁ s ν*(1-q) - ν^2 - R₁ s ν + 4/15*ν*q ≤ s*Φ s (1-s) (ν/s) q := by
  have hx : s*(4*(ν/s)*(1-q) - (ν/s)^2*s*(1+((1-s)+1+c s)*(1-q))) =
      (4*ν - ν^2*(2-s+c s))*(1-q) - ν^2 := by field_simp; ring
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (c_bounds s hs.le).2.2 (sq_nonneg ν))
    (sub_nonneg.mpr hq')
  have h₂ := mul_le_mul_of_nonneg_left (le_max_left (4/15*(ν/s)) ((ν/s)^2/4))
    (mul_nonneg hs.le hq)
  have h₃ : s*q*(4/15*(ν/s)) = 4/15*ν*q := by field_simp; ring
  rw [h₃] at h₂
  unfold Φ C₁
  rw [mul_sub s _ _, hx, ← scale_bv s ν hs]
  unfold bv
  linarith only [h₁,h₂]

private theorem g_bound (j q : ℝ) (hj : 0 ≤ j) (hj' : j ≤ vf)
    (hq : 0 ≤ q) (hq' : q ≤ 1) : g (4/5) j q ≤ K (4/5) j q + j/10 := by
  unfold vf at hj'
  have hk : 16/25 ≤ K (4/5) j q := by
    unfold K
    linarith [mul_nonneg (sq_nonneg j) hq]
  unfold g
  rw [max_le_iff, max_le_iff]
  refine ⟨by linarith, by linarith, ?_⟩
  linarith [mul_le_mul_of_nonneg_right hq' hj]

theorem tail_gain (s ν j δ q : ℝ) (hs : 0 < s) (hs' : s ≤ 1) (hj : 0 ≤ j)
    (hj' : j ≤ vf) (hd : 0 ≤ δ) (hq : 0 ≤ q) (hq' : q ≤ s) (hr : Row s ν j δ q) :
    1 ≤ A s (1-s) (ν/s) j (4/5) q := by
  have hp := phi_bound s ν q hs hq (hq'.trans hs')
  obtain ⟨h₀,h₁⟩ := hr
  unfold A
  rcases max_choice (2*K (4/5) j q/3) (q*g (4/5) j q + 2*(1/20)*(4/5)) with hx | hx <;> rw [hx]
  · have hcost : (1-s)*q + 2*s/3 ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left (hq'.trans hs') (sub_nonneg.mpr hs')]
    have herr := mul_le_mul_of_nonneg_left hcost (mul_nonneg (sq_nonneg j) hq)
    unfold K
    linarith only [hp,h₀,herr,mul_nonneg hd (sub_nonneg.mpr hq')]
  · have hg := mul_le_mul_of_nonneg_left (g_bound j q hj hj' hq (hq'.trans hs')) (mul_nonneg hs.le hq)
    unfold K at hg ⊢
    linarith only [hp,h₁,hg,hq']

private theorem admissible_aux (s ν j : ℝ) (hs : 1/3 ≤ s) (hs' : s ≤ 1)
    (hν : 3/5 ≤ ν) (hν' : ν ≤ 2/3) (hj : 0 < j) (hj' : j ≤ vf)
    (hcap : (1-s)*j ≤ 1/6*vf)
    (hr : (1-s)*(s^2-(ν/vf-s)^2) ≤ 1/6*s^2) :
    Admissible s (1-s) (ν/s) j (4/5) := by
  have hsp : 0 < s := by linarith
  have hvf : 0 < vf := by unfold vf; norm_num
  refine ⟨(le_div_iff₀ hsp).mpr (by unfold vf; linarith),
    (div_le_iff₀ hsp).mpr (by linarith), hj, hj', by norm_num, by norm_num, ?_, ?_⟩
  · rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr hs'), max_le_iff, ← mul_div_assoc]
    refine ⟨(div_le_iff₀ hvf).mpr hcap, ?_⟩
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hsp)
    have heq : (1-s)*(1-(ν/s/vf-1)^2)*s^2 = (1-s)*(s^2-(ν/vf-s)^2) := by
      field_simp
      ring
    rw [heq]
    exact hr
  · have hb : s*bv (ν/s) ≤ ν^2 := by
      unfold bv
      rw [mul_max_of_nonneg _ _ hsp.le, max_le_iff]
      have h₀ : s*(4/15*(ν/s)) = 4/15*ν := by field_simp; ring
      have h₁ : s*((ν/s)^2/4)*s = ν^2/4 := by field_simp; ring
      rw [h₀]
      refine ⟨by linarith [mul_nonneg (by linarith : 0 ≤ ν) (by linarith : 0 ≤ ν-4/15)], ?_⟩
      apply le_of_mul_le_mul_right _ hsp
      rw [h₁]
      linarith [mul_nonneg (sq_nonneg ν) (by linarith : 0 ≤ s-1/4)]
    have hc := mul_le_mul_of_nonneg_left (c_bounds s hsp.le).2.1 (sq_nonneg ν)
    have h₀ : s*(4*(ν/s) - (ν/s)^2*s*(1-s+1+c s)) =
        4*ν - ν^2*(1-s+1+c s) := by field_simp; ring
    apply le_of_mul_le_mul_left _ hsp
    rw [mul_sub s _ _,h₀]
    unfold vf at hj'
    linarith only [hb, hc, hj', mul_le_mul_of_nonneg_right hs' hj.le,
      mul_nonneg (sub_nonneg.mpr hν) (sub_nonneg.mpr hν'), hν]

/-- The two upper rows with explicit parameters. -/
theorem high_first (s : ℝ) (hl : 1/3 ≤ s) (hh : s ≤ 5/8) :
    Admissible s (1-s) ((3/5)/s) (11/30*s) (4/5) ∧
    ∀ q : ℝ, 0 ≤ q → q ≤ s → 1 ≤ A s (1-s) ((3/5)/s) (11/30*s) (4/5) q := by
  have hj : 0 < 11/30*s := by linarith
  have hj' : 11/30*s ≤ vf := by unfold vf; linarith
  constructor
  · apply admissible_aux _ _ _ hl (by linarith) le_rfl (by norm_num) hj hj'
    · unfold vf
      linarith [sq_nonneg (s-1/2)]
    · unfold vf
      linarith [sq_nonneg (5/8-s)]
  · exact fun q hq hq' => tail_gain _ _ _ _ _ (by linarith) (by linarith)
      hj.le hj' (by norm_num) hq hq' (first_row s q hl hh)

theorem high_second (s : ℝ) (hl : 5/8 ≤ s) (hh : s ≤ 1) :
    Admissible s (1-s) ((2/3)/s) (33/40*s-11/40) (4/5) ∧
    ∀ q : ℝ, 0 ≤ q → q ≤ s → 1 ≤ A s (1-s) ((2/3)/s) (33/40*s-11/40) (4/5) q := by
  have hj : 0 < 33/40*s-11/40 := by linarith
  have hj' : 33/40*s-11/40 ≤ vf := by unfold vf; linarith
  constructor
  · apply admissible_aux _ _ _ (by linarith) hh (by norm_num) le_rfl hj hj'
    · unfold vf
      linarith [sq_nonneg (s-2/3)]
    · unfold vf
      linarith [sq_nonneg (s-3/4)]
  · exact fun q hq hq' => tail_gain _ _ _ _ _ (by linarith) hh
      hj.le hj' (by norm_num) hq hq' (second_row s q hl hh)

end
end V6.Weights
