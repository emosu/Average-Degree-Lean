import V6.JointCostBase
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform control for the error bounds. The small quantities needed
are the fourth power of log D divided by √D, and 1/√(log D). -/
namespace V6.Joint.Scalar
open Real Filter
noncomputable section
set_option maxHeartbeats 1600000

variable {D d m k b M : ℕ} {fixed : Bool} {t : ℝ}


structure Control (D : ℕ) (t : ℝ) : Prop where
  pos : 0 < t
  one : 1 ≤ (D:ℝ)
  log_one : 1 ≤ log D
  half : log D ≤ (D:ℝ)/2
  power : (log D)^4 * √(D:ℝ) ≤ t*D
  slow : 1 ≤ t*√(log D)

theorem eventually_control (ht : 0 < t) : ∀ᶠ D : ℕ in atTop, Control D t := by
  have nn : Tendsto (fun D : ℕ => (D:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun D : ℕ => log D) atTop atTop := tendsto_log_atTop.comp nn
  have a := (isLittleO_log_rpow_rpow_atTop (↑(4:ℕ)) (by norm_num : (0:ℝ)<1/2)).bound ht
  have b := isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [nn.eventually_ge_atTop 1, ll.eventually_ge_atTop 1,
    nn.eventually a, nn.eventually b, ll.eventually_ge_atTop ((1/t)^2)] with D hD hl hp hq hs
  have lp : 0 ≤ log D := zero_le_one.trans hl
  simp only [Real.norm_of_nonneg lp,Real.norm_of_nonneg (Nat.cast_nonneg D),id_eq] at hq
  simp only [rpow_natCast,← sqrt_eq_rpow,Real.norm_of_nonneg (sqrt_nonneg _),
    Real.norm_of_nonneg (by positivity : 0 ≤ (log D)^4)] at hp
  refine ⟨ht,hD,hl,by linarith only [hq],?_,?_⟩
  · calc
      _ ≤ t*√(D:ℝ)*√(D:ℝ) := mul_le_mul_of_nonneg_right hp (sqrt_nonneg _)
      _ = _ := by rw [mul_assoc,mul_self_sqrt (Nat.cast_nonneg D)]
  · rw [mul_comm,← div_le_iff₀ ht]
    exact le_sqrt_of_sq_le hs

namespace Control

theorem w (p : Control D t) : 1 ≤ √(log D) :=
  le_sqrt_of_sq_le (by simpa using p.log_one)

theorem s (p : Control D t) : 1 ≤ √(D:ℝ) :=
  le_sqrt_of_sq_le (by simpa using p.one)

theorem wl (p : Control D t) : √(log D) ≤ log D :=
  sqrt_le_iff.mpr ⟨zero_le_one.trans p.log_one,by nlinarith only [p.log_one]⟩

theorem pow4 (p : Control D t) : (log D)^4 ≤ t*D :=
  (le_mul_of_one_le_right (by positivity) p.s).trans p.power

theorem pow3 (p : Control D t) : (log D)^3 ≤ t*D :=
  le_trans (pow_le_pow_right₀ p.log_one (show 3 ≤ 4 by decide)) p.pow4

theorem pow1 (p : Control D t) : log D ≤ t*D := by
  simpa using (pow_le_pow_right₀ p.log_one (show 1 ≤ 4 by decide)).trans p.pow4

theorem slow_log (p : Control D t) : 1 ≤ t*log D :=
  p.slow.trans (mul_le_mul_of_nonneg_left p.wl p.pos.le)

theorem fixed_degree (p : Control D t) (hd : d+m=D) (hf : (m:ℝ) ≤ √(log D)) :
    (D:ℝ) ≤ 2*d := by
  have e : (d:ℝ)+m=D := by exact_mod_cast hd
  linarith only [e,hf,p.wl,p.half]

theorem fixed_size (p : Control D t) (eq : k=m+1) (hf : (m:ℝ) ≤ √(log D)) :
    (k:ℝ) ≤ 2*log D := by
  rw [eq,Nat.cast_add,Nat.cast_one]
  linarith only [p.log_one,hf,p.wl]

theorem drop (p : Control D t) (eq : k=m+1)
    (hf : fixed = true → (m:ℝ) ≤ √(log D)) :
    dropped k fixed ≤ 3*√(log D) := by
  cases fixed
  · simpa [dropped] using (show 1 ≤ 3*√(log D) by linarith only [p.w])
  · simp only [dropped,if_true,eq,Nat.cast_add,Nat.cast_one]
    linarith only [p.w,hf rfl]

end Control
end
end V6.Joint.Scalar
