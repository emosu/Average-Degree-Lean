import V6.JointScalarBase

/-! The contribution at the destinations themselves, including the
nonregular incidences, and the deterministic charge from sparse labels. -/
namespace V6.Joint.Scalar
open Real Filter
noncomputable section
set_option maxHeartbeats 1600000

variable {D d m k b M : ℕ} {fixed : Bool} {t : ℝ}


namespace Control

theorem nonregular (p : Control D t) (eq : k=m+1) (hf : (m:ℝ) ≤ √(log D)) :
    log D * ((k:ℝ)*(log D + 13*√(D:ℝ))) ≤ 28*t*D := by
  have lp := p.log_one
  have k1 := p.fixed_size eq hf
  have h : log D + 13*√(D:ℝ) ≤ 14*log D*√(D:ℝ) := by
    nlinarith only [le_mul_of_one_le_left (sqrt_nonneg (D:ℝ)) lp,
      le_mul_of_one_le_right (zero_le_one.trans lp) p.s]
  calc
    _ ≤ log D * ((2*log D)*(14*log D*√(D:ℝ))) := by gcongr
    _ = 28*((log D)^3 * √(D:ℝ)) := by ring
    _ ≤ 28*((log D)^4 * √(D:ℝ)) := by gcongr <;> first | exact lp | norm_num
    _ ≤ _ := by linarith only [p.power]

theorem first (p : Control D t) (hd : d+m=D) (eq : k=m+1)
    (hf : fixed = true → (m:ℝ) ≤ √(log D))
    (hu : fixed = false → 1 ≤ t*((m:ℝ)+1)) :
    firstAllowance D d k fixed ≤ 650*t*d := by
  have tp := p.pos
  cases fixed
  · simp only [firstAllowance,Bool.false_eq_true,if_false]
    have q : 1 ≤ t*((k:ℝ)+1) := by
      rw [eq,Nat.cast_add,Nat.cast_one]
      linarith only [hu rfl,tp]
    apply le_trans (b := t*d)
    · rw [div_le_iff₀ (by positivity),mul_right_comm]
      exact le_mul_of_one_le_left (Nat.cast_nonneg d) q
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  simp only [firstAllowance,if_true]
  have lp := p.log_one
  have k1 : (k:ℝ)+1 ≤ 3*log D := by linarith only [p.fixed_size eq (hf rfl),lp]
  have u : ((k:ℝ)+1)*(99*(log D)^2) ≤ 297*t*D := by
    calc
      _ ≤ (3*log D)*(99*(log D)^2) := by gcongr
      _ = 297*(log D)^3 := by ring
      _ ≤ _ := by linarith only [p.pow3]
  have w := mul_le_mul_of_nonneg_left (p.fixed_degree hd (hf rfl)) tp.le
  linarith only [u,w,p.nonregular eq (hf rfl)]

theorem deterministic (p : Control D t) (hb : (b:ℝ) ≤ 22*log D)
    (hM : (M:ℝ) ≤ (log D)^2) :
    6*(2*(b:ℝ)+1)*M/D ≤ 270*t := by
  have dp : 0 < (D:ℝ) := zero_lt_one.trans_le p.one
  have u : 2*(b:ℝ)+1 ≤ 45*log D := by linarith only [p.log_one,hb]
  rw [div_le_iff₀ dp]
  calc
    _ ≤ 6*(45*log D)*(log D)^2 := by gcongr
    _ = 270*(log D)^3 := by ring
    _ ≤ _ := by linarith only [p.pow3]

end Control
end
end V6.Joint.Scalar
