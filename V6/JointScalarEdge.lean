import V6.JointScalarFirst
import V6.JointScalarRate

/-! The cost of discarded edges before normalization. -/
namespace V6.Joint.Scalar
open Real Filter
noncomputable section
set_option maxHeartbeats 1600000

variable {D d m k b M : ℕ} {fixed : Bool} {t : ℝ}


namespace Control

theorem extra (p : Control D t) (hd : d+m=D) (eq : k=m+1)
    (hf : fixed = true → (m:ℝ) ≤ √(log D)) :
    dropped k fixed * (if fixed then 4*(D:ℝ) else (d:ℝ)) ≤ 24*t*(d*D) := by
  have tp := p.pos
  have hp := p.drop_log eq hf
  have u : dropped k fixed ≤ 3*t*D := by linarith only [hp,p.pow1]
  cases fixed
  · simp only [Bool.false_eq_true,if_false]
    linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) d),
      show 0 ≤ t*(d*D) by positivity]
  simp only [if_true]
  have ub : dropped k true ≤ 6*t*d := by
    linarith only [u,mul_le_mul_of_nonneg_left (p.fixed_degree hd (hf rfl)) tp.le]
  linarith only [mul_le_mul_of_nonneg_right ub (Nat.cast_nonneg (α:=ℝ) D)]

theorem nonregular_edge (p : Control D t) (hd : d+m=D) (eq : k=m+1)
    (hf : fixed = true → (m:ℝ) ≤ √(log D)) :
    (if fixed then (D:ℝ)*log D*((k:ℝ)*(log D+13*√(D:ℝ))) else 0) ≤ 56*t*(d*D) := by
  have tp := p.pos
  split
  · next h =>
      have q := p.nonregular eq (hf h)
      have ub : log D*((k:ℝ)*(log D+13*√(D:ℝ))) ≤ 56*t*d := by
        linarith only [q,mul_le_mul_of_nonneg_left (p.fixed_degree hd (hf h)) tp.le]
      linarith only [mul_le_mul_of_nonneg_right ub (Nat.cast_nonneg (α:=ℝ) D)]
  · positivity

theorem edge (p : Control D t) (hd : d+m=D) (eq : k=m+1) (hb : (b:ℝ) ≤ 22*log D)
    (hf : fixed = true → (m:ℝ) ≤ √(log D)) :
    edgeAllowance D d k b fixed ≤ 52000*t*(d*D) := by
  have tp := p.pos
  have q : dropped k fixed*(log D)^2*d ≤ 3*t*(d*D) := by
    calc
      _ ≤ (3*log D)*(log D)^2*d := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (p.drop_log eq hf) (sq_nonneg _)) (Nat.cast_nonneg _)
      _ = 3*(log D)^3*d := by ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right p.pow3 (Nat.cast_nonneg (α:=ℝ) d)]
  have h : dropped k fixed*((d:ℝ)*D/log D) ≤ 3*t*(d*D) := by
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (p.drop_rate eq hf) (by positivity)
  unfold edgeAllowance
  dsimp only
  rw [mul_add (dropped k fixed)]
  linarith only [q,h,p.extra hd eq hf,p.nonregular_edge hd eq hf,p.label (d:=d) eq hb hf,
    show 0 ≤ t*(d*D) by positivity]

end Control
end
end V6.Joint.Scalar
