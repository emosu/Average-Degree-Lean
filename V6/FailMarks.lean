import V6.FailLargePoint
import V6.UniKBase
import V6.Low

/-! The normalization at the marked vertices, retaining the finite
correction from k = Δ - deg x + 1. -/
namespace V6.FailWalk
open Color Finset Loss Graph Graph.Chain DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z p δ X u err : ℝ} {V : Type} [Fintype V] {D n : ℕ}
  {P : Color V D} {x y : V} {G : Graph V} {e : Fin D} {A : Finset (Fin D)}
  {L : V → ℝ}

theorem marks_coeff (hs : 0 ≤ s) (low : s ≤ 1/3) :
    1/(1-s) + 4/(11+3*s) ≤ 11/6 := by
  have h : 0 < 1-s := by linarith
  have identity : 11/6 - (1/(1-s) + 4/(11+3*s)) =
      (1-3*s)*(31+11*s)/(6*(1-s)*(11+3*s)) := by
    field_simp
    ring
  rw [← sub_nonneg,identity]
  have : 0 ≤ 1-3*s := by linarith
  positivity

theorem marks_scalar (hs : 0 ≤ s) (low : s ≤ 1/3) (hu : 0 ≤ u) (small : u ≤ δ)
    (sz : z = 1-s+u) (pp : p = 1-s) (he : err ≤ δ)
    (bound : X ≤ s*affine s z + s*(2/3)*z + 1*(z-p) + err) :
    X / z ≤ Weights.J₀ s + 4*δ := by
  have zlow : 2/3 ≤ z := by linarith
  have pos : 0 < z := by linarith
  have f : 0 < 1-s := by linarith
  have base : (s*affine s z + s*(2/3)*z)/z ≤ Weights.J₀ s := by
    calc
      _ = s/z + s*(1+Weights.c s) + s*(2/3) := by
        unfold affine
        field_simp
        ring
      _ ≤ s/(1-s) + s*(1+Weights.c s) + s*(2/3) := by
        exact add_le_add (add_le_add (div_le_div_of_nonneg_left hs f (by linarith))
          le_rfl) le_rfl
      _ = 8/3*s + (1/(1-s)+4/(11+3*s))*s^2 := by
        unfold Weights.c
        field_simp
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (marks_coeff hs low) (sq_nonneg _))
  rw [div_le_iff₀ pos] at base ⊢
  have errScale := mul_le_mul_of_nonneg_right zlow (hu.trans small)
  linarith only [bound,base,he,pp,sz,errScale,hu,small]

namespace Large
variable (B : Large G P x y e A n true)

theorem pay_marks (hd : 0 < D) (blank : P.Blank x y) (L : V → ℝ) :
    B.pay L 1 / B.meanZ =
      Uni.markAvg P x y (fun z => T2 G D L z + (G.p D z:ℝ)) := by
  have one (m : ℕ) : price 1 m = m := by
    by_cases h : m = 0 <;> simp [price,h]
  rw [pay,B.meanZ_marks blank rfl,div_div_div_cancel_right₀ (Nat.cast_pos.mpr hd).ne',
    Uni.markAvg]
  simp only [B.SZ_eq,ite_true,one,B.ha]

theorem marks_step (crit : G.Critical D) (frame : Frame G P x y)
    (low : (G.deg x:ℝ)/D ≤ 1/3) (small : 1/(D:ℝ) ≤ δ)
    (ub : B.pay L 1 ≤ (G.deg x/(D:ℝ))*affine (G.deg x/(D:ℝ)) B.meanZ +
      G.deg x/(D:ℝ)*(2/3)*B.meanZ + max (1:ℝ) (1/4)*(B.meanZ-(G.p D x:ℝ)/D) + δ) :
    Uni.markAvg P x y (fun z => T2 G D L z + (G.p D z:ℝ)) ≤
      Weights.J₀ (G.deg x/(D:ℝ)) + 4*δ := by
  have hd := (crit.deg_pos x).trans_le (crit.cap x)
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
  have p_eq : (G.p D x:ℝ)/D = 1-G.deg x/(D:ℝ) := by
    rw [Graph.p,Nat.cast_sub (crit.cap x),sub_div,div_self dp.ne']
  have card : B.meanZ = 1-G.deg x/(D:ℝ)+1/D := by
    rw [B.meanZ_marks frame.B rfl,B.ha,
      missing_card_start frame.B.empty ((frame.deg x).le.trans (crit.cap x)),frame.deg,
      Nat.cast_add,Nat.cast_one,add_div,← p_eq]
    rfl
  rw [max_eq_left (by norm_num : (1:ℝ) ≥ 1/4)] at ub
  rw [← B.pay_marks hd frame.B]
  exact marks_scalar (by positivity) low (by positivity) small card p_eq le_rfl ub

end Large
end
end V6.FailWalk