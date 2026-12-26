import V6.Low
import Mathlib.Tactic.IntervalCases

/-! The common constants and the bounded-deficiency vertices in Appendix B. -/
namespace V6.Weights
noncomputable section
set_option maxHeartbeats 3800000

def C : ℝ := 39/8 + 1/9 + 1/100
def I (m : ℕ) : ℝ := if m = 0 then 0 else 1
def ψ (m : ℕ) : ℝ :=
  if m = 2 then 3*(2/15) else if m ≤ 12 then min (2/15*m) (5/4) else 5/3
def W (m : ℕ) := 2 - ψ m
def Dc (m : ℕ) := max (6/25 : ℝ) (99/100 - 1/20*(m:ℝ)) - 6/25*I m
def R (m : ℕ) : ℝ := if 3 ≤ m ∧ m ≤ 12 then (m:ℝ)-1 else 0
def L₀ (Δ : ℝ) (m : ℕ) := min (m:ℝ) (2*Δ/3)
def ell (Δ : ℝ) (m : ℕ) := if 13 ≤ m then L₀ Δ m - 1 else 0

def σ : ℝ := 2*(11/40)*(2/15)+11/12*(11/40)^2
def H : ℝ := 2*(11/40)*(5/4)+11*(11/40)^2
def F (m : ℕ) := 2*(11/40)*ψ m + (11/40)^2*R m
def G (q : ℝ) : ℝ :=
  4*(11/40) - σ - H*q*(1-q) + 2*(6/25)*((99/100-6/25)*q-1/20) - 11/12*(6/25)^2*q

def bx (Δ μ j q : ℝ) (m : ℕ) :=
  K μ j q * ell Δ m + 11/40*j*q*R m + 12/25*μ*(R m + I m) + j*ψ m

theorem C_lt : C < 5 := by unfold C; norm_num

theorem G_bound (q : ℝ) : 69/100 ≤ G q := by
  unfold G σ H
  linarith only [sq_nonneg (q-48487/121550)]

theorem small_cost (m : ℕ) (hm : m ≤ 12) (q : ℝ) :
    (m:ℝ) + W m ^2 + Dc m ^2 ≤ C + R m * G q := by
  have h : 0 ≤ R m := by
    unfold R
    split
    · next h =>
      have hm' : (3:ℝ) ≤ m := by exact_mod_cast h.1
      linarith
    · exact le_rfl
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left (G_bound q) h) C)
  interval_cases m <;> norm_num [C,W,ψ,Dc,I,R]

theorem large_cost (m : ℕ) (hm : 13 ≤ m) :
    (m:ℝ) + W m ^2 + Dc m ^2 ≤ C + ((m:ℝ)-39/8) := by
  have hm' : (13:ℝ) ≤ m := by exact_mod_cast hm
  have hψ : ψ m = 5/3 := by simp [ψ, show m ≠ 2 by omega, show ¬ m ≤ 12 by omega]
  have hI : I m = 1 := by simp [I, show m ≠ 0 by omega]
  have hl : 0 ≤ Dc m := by
    unfold Dc
    rw [hI, mul_one]
    exact sub_nonneg.mpr (le_max_left _ _)
  have hh : Dc m ≤ 1/10 := by
    unfold Dc
    rw [hI, sub_le_iff_le_add, max_le_iff]
    constructor <;> linarith
  unfold W C
  rw [hψ]
  linarith only [mul_nonneg hl (sub_nonneg.mpr hh),hh]

/-- Conditions (as:psi), (as:FH) and the bounds on R. -/
theorem common_weights (m : ℕ) :
    0 ≤ ψ m ∧ ψ m ≤ 2 ∧ 2*ψ m ≤ 2*(2/15)*I m + vf*max ((m:ℝ)-1) 0 ∧
    F m ≤ min (σ*min (m:ℝ) 12) H ∧ 0 ≤ R m ∧ R m ≤ 11/12*min (m:ℝ) 12 ∧
    R m + I m ≤ m ∧ (m ≠ 2 → ψ m ≤ 2/15*m) := by
  by_cases hm : m ≤ 12
  · interval_cases m <;> norm_num [I,ψ,R,F,vf,σ,H]
  · have h : (13:ℝ) ≤ m := by exact_mod_cast (show 13 ≤ m by omega)
    have hp : 0 ≤ (m:ℝ)-1 := by linarith
    have h₁ : I m = 1 := by simp [I, show m ≠ 0 by omega]
    have h₂ : ψ m = 5/3 := by simp [ψ, hm, show m ≠ 2 by omega]
    have h₃ : R m = 0 := by simp [R, hm]
    unfold F vf σ H
    rw [h₁, h₂, h₃, max_eq_left hp, min_eq_right (show (12:ℝ) ≤ m by linarith)]
    norm_num [show m ≠ 2 by omega]
    constructor <;> first | linarith | constructor <;> linarith

private theorem Kg (μ j q : ℝ) (hμ : 2/5 ≤ μ) (hμ' : μ ≤ 1)
    (hj : 0 ≤ j) (hj' : j ≤ vf) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ K μ j q ∧ K μ j q ≤ g μ j q ∧ g μ j q ≤ 2 := by
  unfold vf at hj'
  have h₀ : 0 ≤ K μ j q := by unfold K; linarith [sq_nonneg μ, mul_nonneg (sq_nonneg j) hq]
  have h₁ : K μ j q ≤ 5/4 := by
    unfold K
    linarith [mul_le_mul_of_nonneg_left hq' (sq_nonneg j),
      mul_nonneg (by linarith : 0 ≤ μ) (sub_nonneg.mpr hμ'), mul_nonneg hj (sub_nonneg.mpr hj')]
  unfold g
  refine ⟨h₀,le_max_left _ _, ?_⟩
  rw [max_le_iff,max_le_iff]
  refine ⟨by linarith, by linarith, ?_⟩
  linarith [mul_le_mul_of_nonneg_left hq' hj]

/-- Uniform estimates on the weights used at destinations, for every
target deficiency m and all source parameters in the selected ranges. -/
theorem destination_weights (Δ μ j q : ℝ) (m : ℕ) (hΔ : 20 ≤ Δ)
    (hμ : 2/5 ≤ μ) (hμ' : μ ≤ 1) (hj : 0 ≤ j) (hj' : j ≤ vf) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ K μ j q ∧ K μ j q ≤ g μ j q ∧ g μ j q ≤ 2 ∧
    0 ≤ bx Δ μ j q m ∧ bx Δ μ j q m ≤ g μ j q * L₀ Δ m ∧
    bx Δ μ j q m ≤ K μ j q * L₀ Δ m + 24 := by
  obtain ⟨hk,hkg,hg⟩ := Kg μ j q hμ hμ' hj hj' hq hq'
  obtain ⟨hψ,_,_,_,hr,_,hri,hψ'⟩ := common_weights m
  have hμ₀ : 0 ≤ μ := by linarith
  have hI : 0 ≤ I m := by unfold I; split <;> norm_num
  have h₀ : 0 ≤ L₀ Δ m := le_min (by exact Nat.cast_nonneg _) (by linarith)
  have hmin : 13 ≤ m → 13 ≤ L₀ Δ m :=
    fun h => le_min (by exact_mod_cast h) (by linarith)
  have hl : 0 ≤ ell Δ m := by
    unfold ell
    split
    · next h => exact sub_nonneg.mpr (le_trans (by norm_num) (hmin h))
    · exact le_rfl
  refine ⟨hk,hkg,hg,?_,?_⟩
  · unfold bx
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hk hl)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hj) hq) hr))
      (mul_nonneg (mul_nonneg (by norm_num) hμ₀) (add_nonneg hr hI))) (mul_nonneg hj hψ)
  by_cases hm : 13 ≤ m
  · have hz := hmin hm
    have hg' : (12*K μ j q + 12/25*μ + 5*j/3)/13 ≤ g μ j q :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h₁ : I m = 1 := by simp [I, show m ≠ 0 by omega]
    have h₂ : ψ m = 5/3 := by simp [ψ, show m ≠ 2 by omega, show ¬ m ≤ 12 by omega]
    have h₃ : R m = 0 := by simp [R, show ¬ m ≤ 12 by omega]
    unfold bx ell
    rw [if_pos hm,h₁,h₂,h₃]
    unfold vf at hj'
    constructor
    · linarith only [hg',mul_nonneg (sub_nonneg.mpr hkg) (sub_nonneg.mpr hz)]
    · linarith only [hk,hμ',hj']
  · have hm' : (m:ℝ) ≤ 12 := by exact_mod_cast (show m ≤ 12 by omega)
    have hl' : L₀ Δ m = (m:ℝ) := min_eq_left (by linarith)
    have hg' : 12/25*μ+(11/40*q+2/15)*j ≤ g μ j q :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hm₀ : (0:ℝ) ≤ m := Nat.cast_nonneg _
    suffices hb : bx Δ μ j q m ≤ g μ j q * L₀ Δ m by
      refine ⟨hb,hb.trans ?_⟩
      rw [hl']
      linarith [mul_le_mul_of_nonneg_right hg hm₀, mul_nonneg hk hm₀]
    unfold bx ell
    rw [if_neg hm,hl']
    apply le_trans _ (mul_le_mul_of_nonneg_right hg' hm₀)
    by_cases h : m = 2
    · subst m
      norm_num [I,R,ψ]
      unfold vf at hj'
      linarith [mul_nonneg hj hq]
    · linarith only [mul_le_mul_of_nonneg_left (hψ' h) hj,
        mul_le_mul_of_nonneg_left hri hμ₀,
        mul_le_mul_of_nonneg_left (show R m ≤ (m:ℝ) by linarith) (mul_nonneg hj hq)]

end
end V6.Weights
