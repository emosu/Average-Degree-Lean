import V6.LowTailFactors
import V6.LowCoefTypes
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Summation of both weighted pointwise bounds from Lemma 3.5. -/
namespace V6.LowTail
open Finset
noncomputable section
set_option maxHeartbeats 1300000

variable {α : Type} {T : Finset α} {D r d f : ℝ}
  {v N C E I S : α → ℝ}

private theorem sum_estimate {L R w : α → ℝ} {j A B m x y Z : ℝ}
    (ma : 0 < m) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : ∑ i ∈ T, L i ≤ x) (hy : ∑ i ∈ T, R i ≤ y)
    (bound : ∀ i ∈ T, w i ≤ A*L i+B*R i)
    (final : Z + (A*x+B*y)/m ≤ j) :
    Z + (∑ i ∈ T, w i)/m ≤ j := by
  refine le_trans ?_ final
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ ma.le
  refine (sum_le_sum bound).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private theorem uniform_majorant {u n z : ℝ} (hr : 0 < r) (hs : r < 1/3)
    (dp : 0 < d) (up : 0 ≤ u) (hu : u ≤ 1/d) (hz : 0 ≤ z) :
    c*(1-a r^2)*((1+a r)*n+(1+u)*(2+a r+u)*z) ≤
      c*Q (a r)*n+c*P (a r)*(1+1/d)*(1+(1/d)/2)*z := by
  obtain ⟨ap,aq⟩ := a_bounds hr hs
  have c0 : 0 < c := by unfold c; norm_num
  have z₁ : 0 ≤ 1-a r^2 := by nlinarith only [ap,aq]
  have left : 1+u ≤ 1+1/d := by linarith
  have right : 2+a r+u ≤ (2+a r)*(1+(1/d)/2) := by
    linarith only [hu,mul_nonneg ap.le (one_div_pos.mpr dp).le]
  have comb := mul_le_mul left right (by positivity) (by positivity)
  have major := mul_le_mul_of_nonneg_right comb (mul_nonneg (mul_nonneg c0.le z₁) hz)
  unfold P Q
  linarith only [major]

theorem uniform_rows (hD : 0 < D) (hd : 2 ≤ d) (hr : 0 < r) (hs : r < 1/3)
    (he : r = d/D) (hf : f = D-d+1)
    (hN : ∑ t ∈ T, N t ≤ 5*f) (hCE : ∑ t ∈ T, (C t+E t) ≤ (d-2)*(f+1))
    (range : ∀ t ∈ T, LowCoef.Range r (v t))
    (z : ∀ t ∈ T, 0 ≤ C t + E t)
    (b : ∀ t ∈ T, 2*LowCoef.F r (v t)*S t ≤ c*(1-a r^2)*
      ((1+a r)*N t + (1+LowCoef.tau D r (v t))*(2+a r+LowCoef.tau D r (v t))*(C t+E t))) :
    g₀ r + (∑ t ∈ T, 2*LowCoef.F r (v t)*S t)/(d*f) ≤ L r D := by
  obtain ⟨_,_,dp,fp⟩ := degrees hD hd hs he hf
  obtain ⟨ap,aq⟩ := a_bounds hr hs
  have c0 : 0 < c := by unfold c; norm_num
  have z₁ : 0 ≤ 1-a r^2 := by nlinarith only [ap,aq]
  have p : 0 ≤ P (a r) := mul_nonneg z₁ (by linarith)
  have q : 0 ≤ Q (a r) := mul_nonneg z₁ (by linarith)
  have mu : 3/D ≤ 1/d := by
    rw [div_le_div_iff₀ hD dp]
    have p₀ := (div_lt_iff₀ hD).mp (he ▸ hs : d/D < 1/3)
    linarith
  refine sum_estimate (mul_pos dp fp) (A := c*Q (a r))
    (B := c*P (a r)*(1+1/d)*(1+(1/d)/2)) (by positivity) (by positivity)
    hN hCE ?_ (uniform_total hD hd hr hs he hf)
  intro t ht
  have e := range t ht
  exact (b t ht).trans (uniform_majorant hr hs dp (e.taupos hD).le
    ((e.tau_small hD).trans mu) (z t ht))

theorem large_rows (hD : 0 < D) (hd : 2 ≤ d) (hr : 0 < r) (hs : r < 1/3)
    (he : r = d/D) (hf : f = D-d+1)
    (hN : ∑ t ∈ T, N t ≤ 5*f)
    (hCI : ∑ t ∈ T, (C t+I t) ≤ (d-2)*f+500*(d-2)*Real.sqrt f)
    (b : ∀ t ∈ T, 2*LowCoef.F r (v t)*S t ≤ (1+3*r)*N t+c*(1+3/D)*(C t+I t)) :
    g₀ r + (∑ t ∈ T, 2*LowCoef.F r (v t)*S t)/(d*f) ≤ Lstar r + 1600/Real.sqrt D := by
  obtain ⟨_,_,dp,fp⟩ := degrees hD hd hs he hf
  have c0 : 0 < c := by unfold c; norm_num
  exact sum_estimate (mul_pos dp fp) (A := 1+3*r) (B := c*(1+3/D))
    (by positivity) (by positivity) hN hCI b (large_total hD hd hr hs he hf)

end
end V6.LowTail
