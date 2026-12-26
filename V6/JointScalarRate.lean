import V6.JointScalarBase

/-! Coefficient of the unknown terminal weight. The same estimates
also control the small terminal label bill in both ranges. -/
namespace V6.Joint.Scalar
open Real Filter
noncomputable section
set_option maxHeartbeats 1600000

variable {D d m k b M : ℕ} {fixed : Bool} {t : ℝ}


namespace Control

theorem drop_log (p : Control D t) (eq : k=m+1)
    (hf : fixed = true → (m:ℝ) ≤ √(log D)) :
    dropped k fixed ≤ 3*log D :=
  (p.drop eq hf).trans (by linarith only [p.wl])

theorem drop_rate (p : Control D t) (eq : k=m+1)
    (hf : fixed = true → (m:ℝ) ≤ √(log D)) :
    dropped k fixed / log D ≤ 3*t := by
  rw [div_le_iff₀ (zero_lt_one.trans_le p.log_one)]
  have h := mul_le_mul_of_nonneg_right p.slow (sqrt_nonneg (log D))
  rw [one_mul,mul_assoc,mul_self_sqrt (zero_le_one.trans p.log_one)] at h
  linarith only [p.drop eq hf,h]

theorem rate (p : Control D t) (eq : k=m+1) (hb : (b:ℝ) ≤ 22*log D)
    (hf : fixed = true → (m:ℝ) ≤ √(log D)) :
    edgeRate D k b fixed ≤ 28*t := by
  have lp := zero_lt_one.trans_le p.log_one
  have u : (dropped k fixed+b)/(log D)^2 ≤ 25*t := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [p.drop_log eq hf,hb,mul_le_mul_of_nonneg_right p.slow_log lp.le]
  unfold edgeRate
  dsimp only
  linarith only [p.drop_rate eq hf,u]

theorem label (p : Control D t) (eq : k=m+1) (hb : (b:ℝ) ≤ 22*log D)
    (hf : fixed = true → (m:ℝ) ≤ √(log D)) :
    (d:ℝ)*(dropped k fixed+1+(b:ℝ)*(1+b))*(99*(log D)^2+1) ≤ 51000*t*(d*D) := by
  have lp := p.log_one
  have s2 : log D ≤ (log D)^2 := by nlinarith
  have add : 1+(b:ℝ) ≤ 23*log D := by linarith only [lp,hb]
  have u : dropped k fixed+1+(b:ℝ)*(1+b) ≤ 510*(log D)^2 := by
    have ub : (b:ℝ)*(1+b) ≤ (22*log D)*(23*log D) := by gcongr
    linarith only [p.drop_log eq hf,lp,s2,ub]
  have w : 99*(log D)^2+1 ≤ 100*(log D)^2 := by linarith only [lp,s2]
  calc
    _ ≤ (d:ℝ)*(510*(log D)^2)*(100*(log D)^2) := by gcongr
    _ = 51000*(log D)^4*d := by ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right p.pow4 (Nat.cast_nonneg (α:=ℝ) d)]

end Control
end
end V6.Joint.Scalar
