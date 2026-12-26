import V6.JointCostBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic normalization of the two joint estimates of Section 7
and their common convex consequence. -/
namespace V6.Joint
noncomputable section
set_option maxHeartbeats 1700000
variable {d D h X C C' g κ A B E W U F r T δ ε : ℝ}

/-- Apply the small increase of this layer, paying its error at most once. -/
theorem normalize_second (hd : 0 < d) (hD : 0 < D) (hh : 1 ≤ h)
    (hx : 0 ≤ X) (hxd : X ≤ d) (hdD : d ≤ D) (hc : C' ≤ d)
    (hstep : h*C' ≤ h*C + d) (hg : 0 ≤ g) (ha : 0 ≤ A)
    (hw : W ≤ g*X*(d-C) + (d*(B*g) + C'*(2/3*κ*D+A)) + g*E) :
    W/(d*D) ≤ (1-C'/d)*(X/D)*g + 2/3*(C'/d)*κ +
      g*(1/h + B/D + E/(d*D)) + A/D := by
  have hp : 0 < h := zero_lt_one.trans_le hh
  have step : C'-C ≤ d/h := (le_div_iff₀ hp).mpr (by linarith only [hstep])
  have s : X*(C'-C) ≤ D*(d/h) :=
    (mul_le_mul_of_nonneg_left step hx).trans
      (mul_le_mul_of_nonneg_right (hxd.trans hdD) (div_nonneg hd.le hp.le))
  apply (div_le_iff₀ (mul_pos hd hD)).mpr
  refine hw.trans ?_
  calc
    _ ≤ g*X*(d-C') + g*(D*(d/h)) + (d*(B*g) + C'*(2/3*κ*D) + d*A) + g*E := by
      linarith only [mul_le_mul_of_nonneg_left s hg, mul_le_mul_of_nonneg_right hc ha]
    _ = _ := by field_simp; ring

/-- The same increase and incidence bounds work simultaneously for all
weights. The affine combination attains its maximum at an endpoint. -/
theorem normalize_joint (hd : 0 < d) (hD : 0 < D) (hc0 : 0 ≤ C') (hc : C' ≤ d)
    (hg : 0 ≤ g) (hgT : g ≤ T) (haT : A ≤ T) (hr : 0 ≤ r) (hrT : r ≤ T)
    (hf : 0 ≤ F) (he : 0 ≤ E) (hb : 0 ≤ B)
    (hfeb : F/d+E/(d*D)+B/D ≤ δ) (hhδ : 1/h ≤ δ)
    (hDδ : 1/D ≤ δ) (hε : (4*T+2)*δ ≤ ε)
    (hu : U/d ≤ 1-C'/d+F/d)
    (hw : W/(d*D) ≤ (1-C'/d)*(X/D)*g + 2/3*(C'/d)*κ +
      g*(1/h + B/D + E/(d*D)) + A/D) :
    U/d ≤ 1-C'/d+ε ∧
    W/(d*D) ≤ (1-C'/d)*(X/D)*g + 2/3*(C'/d)*κ + ε ∧
    r/d*U + W/(d*D) ≤ max (X/D*g+r) (2*κ/3) + ε := by
  have hT := hg.trans hgT
  have hδ := (one_div_pos.mpr hD).le.trans hDδ
  have hTδ := mul_nonneg hT hδ
  have f : F/d ≤ δ := by
    linarith only [hfeb,div_nonneg he (mul_pos hd hD).le,div_nonneg hb hD.le]
  have rδ : r*(F/d) ≤ T*δ :=
    (mul_le_mul_of_nonneg_left f hr).trans (mul_le_mul_of_nonneg_right hrT hδ)
  have gδ : g*(1/h+B/D+E/(d*D)) ≤ T*(2*δ) := by
    have aux : 1/h+B/D+E/(d*D) ≤ 2*δ := by
      linarith only [hfeb,hhδ,div_nonneg hf hd.le]
    exact (mul_le_mul_of_nonneg_left aux hg).trans
      (mul_le_mul_of_nonneg_right hgT (mul_nonneg (by norm_num) hδ))
  have aδ : A/D ≤ T*δ := by
    rw [div_eq_mul_one_div A D]
    exact (mul_le_mul_of_nonneg_right haT (one_div_pos.mpr hD).le).trans
      (mul_le_mul_of_nonneg_left hDδ hT)
  refine ⟨by linarith only [hu,f,hδ,hTδ,hε], by linarith only [hw,gδ,aδ,hδ,hTδ,hε],?_⟩
  let K := max (X/D*g+r) (2*κ/3)
  have l : (1-C'/d)*(X/D*g+r) ≤ (1-C'/d)*K :=
    mul_le_mul_of_nonneg_left (le_max_left _ _)
      (sub_nonneg.mpr ((div_le_one hd).mpr hc))
  have u : (C'/d)*(2*κ/3) ≤ (C'/d)*K :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hc0 hd.le)
  have fmul := mul_le_mul_of_nonneg_left hu hr
  change _ ≤ K + ε
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [l,u,fmul,hw,rδ,gδ,aδ,hε,hδ]

end
end V6.Joint
