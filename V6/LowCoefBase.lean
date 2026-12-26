import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Pointwise weights in the square estimate for marks, Lemma 3.5. -/
namespace V6.LowCoef
noncomputable section
set_option maxHeartbeats 2200000

def g (r : ℝ) := (1-3*r)/(1-r)
def a (r : ℝ) := r/(1-2*r)
def omg (r : ℝ) := r*(1-2*r)/(1-3*r)
def hh (r v : ℝ) := 1-r-v
def eps (r v : ℝ) := (v-r)/hh r v
def U (r v : ℝ) := 1+v/hh r v
def V (r v : ℝ) := 1+r/hh r v
def theta (r v : ℝ) := omg v ^ 2 / (omg r ^ 2 + omg v ^ 2)
def F (r v : ℝ) := r/v*g v*theta r v
def T (r v : ℝ) := 2*omg r*omg v/(omg r ^ 2 + omg v ^ 2)
def c : ℝ := 1+1/48
def tau (D r v : ℝ) := 1/(D*hh r v)
def W (D r v : ℝ) := (D*r-2)*tau D r v

structure Range (r v : ℝ) : Prop where
  rp : 0 < r
  rs : r < 1/3
  vp : 0 < v
  vs : v < 1/3

variable {r v D : ℝ}

theorem Range.flip (h : Range r v) : Range v r := ⟨h.vp,h.vs,h.rp,h.rs⟩
theorem Range.hpos (h : Range r v) : 0 < hh r v := by unfold hh; linarith [h.rs,h.vs]
theorem Range.two (h : Range r v) : 0 < 1-2*r := by linarith [h.rs]
theorem Range.three (h : Range r v) : 0 < 1-3*r := by linarith [h.rs]
theorem Range.opos (h : Range r v) : 0 < omg r := div_pos (mul_pos h.rp h.two) h.three
theorem Range.gpos (h : Range r v) : 0 < g r := div_pos h.three (by linarith [h.rs])
theorem Range.apos (h : Range r v) : 0 < a r := div_pos h.rp h.two
theorem Range.alt (h : Range r v) : a r < 1 :=
  (div_lt_one h.two).mpr (by linarith [h.rs])
theorem Range.one_a (h : Range r v) : 0 ≤ 1 - a r ^ 2 := by nlinarith [h.apos,h.alt]
theorem Range.U1 (h : Range r v) : 1 ≤ U r v := le_add_of_nonneg_right (div_pos h.vp h.hpos).le
theorem Range.V1 (h : Range r v) : 1 ≤ V r v := le_add_of_nonneg_right (div_pos h.rp h.hpos).le
theorem Range.upos (h : Range r v) : 0 < U r v := zero_lt_one.trans_le h.U1
theorem Range.vpos (h : Range r v) : 0 < V r v := zero_lt_one.trans_le h.V1
theorem Range.taupos (h : Range r v) (d : 0 < D) : 0 < tau D r v :=
  div_pos zero_lt_one (mul_pos d h.hpos)
theorem Range.den (h : Range r v) : 0 < omg r ^ 2 + omg v ^ 2 :=
  add_pos (pow_pos h.opos _) (pow_pos h.flip.opos _)
theorem Range.fpos (h : Range r v) : 0 < F r v :=
  mul_pos (mul_pos (div_pos h.rp h.vp) h.flip.gpos) (div_pos (pow_pos h.flip.opos _) h.den)
theorem Range.tpos (h : Range r v) : 0 < T r v :=
  div_pos (mul_pos (mul_pos (by norm_num) h.opos) h.flip.opos) h.den
theorem Range.tle (h : Range r v) : T r v ≤ 1 := by
  unfold T
  rw [div_le_iff₀ h.den]
  nlinarith [sq_nonneg (omg r - omg v)]

theorem Range.theta_add (h : Range r v) : theta r v + theta v r = 1 := by
  unfold theta
  rw [add_comm (omg v ^ 2) (omg r ^ 2),← add_div,add_comm (omg v ^ 2) (omg r ^ 2)]
  exact div_self h.den.ne'

theorem Range.F_diag (h : Range r v) : 2 * F r r = g r := by
  have a := (show Range r r from ⟨h.rp,h.rs,h.rp,h.rs⟩).theta_add
  unfold F
  rw [div_self h.rp.ne']
  nlinarith [congrArg (fun w : ℝ => w*g r) a]

theorem Range.eps_eq (_h : Range r v) : eps r v = U r v - V r v := by
  unfold eps U V
  rw [sub_div]
  ring

theorem Range.weight_identity (h : Range r v) :
    2 * F r v * U r v * V r v =
      (1 - a r ^ 2) * (1 - eps r v ^ 2) * T r v := by
  have id : r/v*g v*omg v*U r v*V r v = (1-a r^2)*(1-eps r v^2)*omg r := by
    have hv : 0 < 1-v := by linarith [h.vs]
    have v₀ := h.vp
    have v₃ := h.flip.three
    have r₂ := h.two
    have r₃ := h.three
    have h₀ := h.hpos
    have k₁ : r/v*g v*omg v = r*(1-2*v)/(1-v) := by
      unfold g omg
      field_simp
      ring
    have k₂ : (1-a r^2)*omg r = r*(1-r)/(1-2*r) := by
      unfold a omg
      field_simp
      <;> ring
    have k₃ : U r v * V r v = (1-r)*(1-v)/hh r v^2 := by
      unfold U V
      field_simp
      unfold hh
      ring
    have k₄ : 1-eps r v^2 = (1-2*r)*(1-2*v)/hh r v^2 := by
      unfold eps
      field_simp
      unfold hh
      ring
    rw [k₁,mul_assoc _ (U r v),k₃,mul_right_comm _ _ (omg r),k₂,k₄]
    field_simp
    <;> ring
  unfold F theta T
  rw [show 2 * (r / v * g v * (omg v ^ 2 / (omg r ^ 2 + omg v ^ 2))) * U r v * V r v =
    (r/v*g v*omg v*U r v*V r v)*(2*omg v)/(omg r ^ 2 + omg v ^ 2) by ring]
  rw [id]
  ring

end
end V6.LowCoef
