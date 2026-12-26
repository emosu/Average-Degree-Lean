import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two numerical estimates at the end of Lemma 3.5. All degree
parameters are real. The second estimate makes its error explicit. -/
namespace V6.LowTail
noncomputable section
set_option maxHeartbeats 900000

def g₀ (r : ℝ) := (1-3*r)/(1-r)
def a (r : ℝ) := r/(1-2*r)
def P (z : ℝ) := (1-z^2)*(2+z)
def Q (z : ℝ) := (1-z^2)*(1+z)
def c : ℝ := 1+1/48
def L (r Δ : ℝ) := 3-a r-2*(a r)^3+1/16+9/8*(max (1-6*r) 0)^2+40/Δ
def Lstar (r : ℝ) := 2*(1-r)+3/2*max (1-6*r) 0

variable {r d Δ : ℝ}

theorem a_bounds (hr : 0 < r) (hs : r < 1/3) : 0 < a r ∧ a r < 1 := by
  have h : 0 < 1-2*r := by linarith
  exact ⟨div_pos hr h, (div_lt_iff₀ h).mpr (by linarith)⟩

private theorem base (hr : 0 < r) (hs : r < 1/3) :
    g₀ r + c*P (a r) ≤ 3-a r-2*(a r)^3+1/16 := by
  obtain ⟨p,q⟩ := a_bounds hr hs
  have gp : g₀ r*(1+a r) = 1-a r := by
    have hr₁ : 0 < 1-r := by linarith
    have hr₂ : 0 < 1-2*r := by linarith
    unfold g₀ a
    field_simp
    ring
  have u : P (a r) ≤ 3 := by
    unfold P
    linarith only [q,mul_nonneg (sq_nonneg (a r)) (by linarith : 0 ≤ 2+a r)]
  have z : g₀ r + P (a r) ≤ 3-a r-2*(a r)^3 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1+a r)
    unfold P
    linarith only [gp,mul_nonneg (pow_nonneg p.le 3) (sub_nonneg.mpr q.le)]
  unfold c
  linarith only [u,z]

private theorem slope (hr : 0 < r) (hs : r < 1/3) :
    5*c*Q (a r)-40*r ≤ 5*c*(1-6*r) := by
  obtain ⟨p,_⟩ := a_bounds hr hs
  have rel : a r = r*(1+2*a r) := by
    have hr₂ : 0 < 1-2*r := by linarith
    unfold a
    field_simp
  have le : (1+2*a r)*(1-a r) ≤ 3/2 := by
    linarith only [sq_nonneg (2*a r - 1/2)]
  have pr := mul_le_mul_of_nonneg_left le hr.le
  have eq := congrArg (fun z => z*(1-a r)) rel
  dsimp only at eq
  unfold c Q
  linarith only [pr,eq,hr,pow_nonneg p.le 3]

private theorem correction (hr : 0 < r) (hs : r < 1/3) (hd : 0 < d) :
    (5*c*Q (a r)-40*r)*(1/d) - 3*c*P (a r)*(1/d)^2 ≤
      9/8*(max (1-6*r) 0)^2 := by
  obtain ⟨p,q⟩ := a_bounds hr hs
  have pos := div_pos (show (0:ℝ)<1 by norm_num) hd
  have hl := mul_le_mul_of_nonneg_right (slope hr hs) pos.le
  by_cases h : 0 < 1-6*r
  · have u : a r < 1/4 := (div_lt_iff₀ (by linarith : 0 < 1-2*r)).mpr (by linarith)
    have b : 2 ≤ P (a r) := by
      have m : 0 ≤ 1-2*a r-(a r)^2 := by
        linarith only [u,mul_nonneg p.le (sub_nonneg.mpr q.le)]
      unfold P
      linarith only [mul_nonneg p.le m]
    have k : 6 ≤ 3*c*P (a r) := by unfold c; linarith only [b]
    have tr := mul_le_mul_of_nonneg_right k (sq_nonneg (1/d))
    rw [max_eq_left h.le]
    have sq := sq_nonneg (12*(1/d)-5*c*(1-6*r))
    unfold c at *
    linarith only [hl,tr,sq,sq_nonneg (1-6*r)]
  · have p0 : 0 ≤ P (a r) := by
      exact mul_nonneg (by linarith only [p,q,mul_nonneg p.le (sub_nonneg.mpr q.le)])
        (by linarith)
    have c0 : 0 < c := by unfold c; norm_num
    have t := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) pos.le
    have k := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 3*c) p0) (sq_nonneg (1/d))
    unfold c at *
    linarith only [hl,k,t,sq_nonneg (max (1-6*r) 0)]

private theorem reciprocal (hr : 0 < r) (hd : 2 ≤ d) (he : r = d/Δ) :
    0 < Δ ∧ r*(1/d) = 1/Δ := by
  have pd : 0 < d := by linarith
  have pD : 0 < Δ := by
    by_contra hn
    exact (not_lt.mpr (he.le.trans (div_nonpos_of_nonneg_of_nonpos pd.le
      (le_of_not_gt hn)))) hr
  refine ⟨pD,?_⟩
  rw [he]
  field_simp
  exact mul_comm _ _

theorem uniform_bound (hr : 0 < r) (hs : r < 1/3) (hd : 2 ≤ d) (he : r = d/Δ) :
    g₀ r + (5*c/d)*Q (a r) + (1-3/d^2)*c*P (a r) ≤ L r Δ := by
  obtain ⟨_,eq⟩ := reciprocal hr hd he
  have bound := correction hr hs (by linarith : 0 < d)
  unfold L
  simp only [div_eq_mul_inv,← inv_pow] at eq bound ⊢
  linarith only [base hr hs,eq,bound]

theorem large_bound (hr : 0 < r) (hs : r < 1/3) (hd : 2 ≤ d) (he : r = d/Δ) :
    g₀ r + c + (5-2*c)/d ≤ Lstar r + 24/Δ := by
  obtain ⟨pd,eq⟩ := reciprocal hr hd he
  have hy : 0 < d := by linarith
  have hv : 0 < 1-r := by linarith
  have inv := div_pos (show (0:ℝ)<1 by norm_num) hy
  have invD := div_pos (show (0:ℝ)<1 by norm_num) pd
  have cap : 1/d ≤ 1/2 := (div_le_iff₀ hy).mpr (by linarith)
  have ez : (5-2*c)/d = (5-2*c)*(1/d) := by ring
  have eD : 24/Δ = 24*(1/Δ) := by ring
  unfold Lstar
  rw [ez,eD]
  by_cases high : 1/8 ≤ r
  · have g : g₀ r ≤ 2*(1-r)-c := by
      apply (div_le_iff₀ hv).mpr
      unfold c
      linarith only [high,sq_nonneg (r-1/8)]
    have hi := mul_le_mul_of_nonneg_right high inv.le
    unfold c at *
    linarith only [g,hi,eq,invD,le_max_right (1-6*r) 0]
  · have g : g₀ r ≤ 1-2*r := by
      apply (div_le_iff₀ hv).mpr
      linarith only [sq_nonneg r]
    have lo := mul_le_mul_of_nonneg_left cap (by linarith : 0 ≤ 1-8*r)
    unfold c at *
    linarith only [g,lo,eq,hr,invD,le_max_left (1-6*r) 0]

end
end V6.LowTail
