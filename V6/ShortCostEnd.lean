import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Numerical estimate in Lemma 4.2. Here p denotes the reciprocal of
k and w is the coefficient denoted by w₀ in the manuscript. -/
namespace V6.ShortCost
noncomputable section
set_option maxHeartbeats 1700000

def expression (s r u p w e τ R l : ℝ) :=
  r*(1-s+(1+e)*u)+(r-R)*(s-3*u+τ*l)+R*((1-p)*l+2*(s-3*u)*p)+
  (s-l)*(9*l+R)+w*u*l

def left (s r u w e τ : ℝ) :=
  r*(1-s+(1+e)*u) + r*(s-3*u) + (9*s+w*u+r*τ)^2/36

def right (s r u p w e : ℝ) :=
  r*(1-s+(1+e)*u) + r*(s+2*(s-3*u)*p) + (9*s+w*u-r*p)^2/36

variable {s r u p w e τ R l B : ℝ}

/-- The expression is affine in R. The two completed squares are valid
even when r vanishes and both endpoints coincide. -/
theorem endpoints (hR : 0 ≤ R) (hr : R ≤ r)
    (ha : left s r u w e τ ≤ B) (hb : right s r u p w e ≤ B) :
    expression s r u p w e τ R l ≤ B := by
  let slope := 3*u + 2*(s-3*u)*p - (τ+p)*l
  rcases le_total slope 0 with g|g
  · refine le_trans ?_ ha
    have neg := mul_nonpos_of_nonneg_of_nonpos hR g
    unfold slope at neg
    unfold expression left
    linarith only [neg,sq_nonneg (18*l-(9*s+w*u+r*τ))]
  · refine le_trans ?_ hb
    have pos := mul_nonneg (sub_nonneg.mpr hr) g
    unfold slope at pos
    unfold expression right
    linarith only [pos,sq_nonneg (18*l-(9*s+w*u-r*p))]

theorem small (hR : 0 ≤ R) (hr : R ≤ r) (rs : r ≤ s)
    (us : 22*u ≤ s) (hs : 3*u ≤ 1-s) (hu : 0 ≤ u)
    (hp : 0 ≤ p) (hp' : p ≤ 1/4) (hw : 0 ≤ w) (hw' : w ≤ 22)
    (he : e ≤ 4) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    expression s r u p w e τ R l ≤ 5*s := by
  have rn := hR.trans hr
  have sn := rn.trans rs
  have en : 0 ≤ 1-s+5*u := by linarith
  have a := mul_le_mul_of_nonneg_right he hu
  have mix : r*(1-s+(1+e)*u) ≤ s*(1-s+5*u) :=
    (mul_le_mul_of_nonneg_left (by linarith : 1-s+(1+e)*u ≤ 1-s+5*u) rn).trans
      (mul_le_mul_of_nonneg_right rs en)
  have cap : s*(1-s+5*u)+(3/2+121/36)*s^2 ≤ 5*s := by
    linarith only [mul_le_mul_of_nonneg_left hs sn,
      mul_nonneg sn (show 0 ≤ 1-s by linarith),sq_nonneg s]
  have p₁ := mul_le_mul_of_nonneg_left hp' sn
  have p₂ := mul_nonneg hu hp
  have m₁ : r*(s-3*u) ≤ 3/2*s^2 := by
    linarith only [mul_nonneg rn hu,mul_le_mul_of_nonneg_right rs sn,sq_nonneg s]
  have m₂ : r*(s+2*(s-3*u)*p) ≤ 3/2*s^2 := by
    have mid : s+2*(s-3*u)*p ≤ 3/2*s := by linarith only [p₁,p₂]
    linarith only [mul_le_mul_of_nonneg_left mid rn,mul_le_mul_of_nonneg_right rs sn]
  have wt : w*u ≤ s := (mul_le_mul_of_nonneg_right hw' hu).trans us
  have aτ := (mul_le_mul_of_nonneg_left hτ' rn).trans (show r*1 ≤ s by linarith)
  have rp := mul_le_mul rs hp' hp sn
  have b₁ : (9*s+w*u+r*τ)^2 ≤ (11*s)^2 := by
    have h : 0 ≤ 9*s+w*u+r*τ := by positivity
    exact pow_le_pow_left₀ h (by linarith only [wt,aτ]) 2
  have b₂ : (9*s+w*u-r*p)^2 ≤ (11*s)^2 := by
    have h : 0 ≤ 9*s+w*u-r*p := by linarith only [sn,rp,mul_nonneg hw hu]
    exact pow_le_pow_left₀ h (by linarith only [wt,sn,mul_nonneg rn hp]) 2
  apply endpoints hR hr
  · unfold left
    linarith only [mix,m₁,b₁,cap]
  · unfold right
    linarith only [mix,m₂,b₂,cap]

end
end V6.ShortCost
