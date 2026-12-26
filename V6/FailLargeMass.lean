import V6.FailLargeTest
import V6.FailLargeLimits
import V6.FailDrawCoverage
import V6.FailSuccessMean

/-! Reinsert the selected paths and bound their residual restoration cost. -/
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {A : Finset (Fin D)} {G : Graph V} {e : Fin D} {l n : ℕ} {marks : Bool}
  {F : Space P x y → Fin D → V → Finset (V × V)} {s : ℝ}
open DCount Persist Graph Graph.Chain FailCover FailOmit

namespace Large
variable (B : Large G P x y e A n marks)

variable {L : V → ℝ} {ε : ℝ}

theorem coverage_full (crit : G.Critical D) (frame : Frame G P x y) (hd : 64 ≤ D)
    (ep : 0 < ε) (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ Batch.reference G D t) :
    (1-Batch.factor D 0)*B.massRate L ≤ B.cost (fun Q => (B.q Q).fullTests ε) +
      2*ε + 14/D + Batch.coverFee D 0 := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have raw := mean_coverage_full crit frame hd B.q ep lp cap
  have eq : Batch.factor D 0 = 13/(Real.log D)^2 := by unfold Batch.factor; norm_num
  unfold massRate cost Batch.coverFee
  rw [eq,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (D:ℝ)^3)]
  refine raw.trans_eq ?_
  simp only [Nat.add_zero]
  field_simp
  ring

theorem account (crit : G.Critical D) (frame : Frame G P x y)
    (hd : 64 ≤ D) (hk : 200 ≤ A.card) (hkε : 271 ≤ ε*A.card) (ll : 40 ≤ n)
    (ep : 0 < ε) (avg : B.walkRate (Batch.reference G D) ≤ 200) :
    B.restore (fun Q => (B.q Q).fullTests ε) ≤
      familyRate ⌈24/((ε/2)/2)^6⌉₊ 200 D + 2*ε + 800/ε/A.card := by
  have u := restore_mean crit frame hd B.q ep (by rwa [← B.ha]) (by rwa [← B.ha]) ll
    (Batch.reference G D) (fun _ => Nat.cast_nonneg _) (Batch.ref_large G D) (K:=200) avg
  rw [← B.ha] at u
  exact u

theorem mass_full (crit : G.Critical D) (frame : Frame G P x y) (hd : 64 ≤ D)
    (hk : 200 ≤ A.card) (hkε : 271 ≤ ε*A.card) (hl : 0 < l) (ll : 40 ≤ n)
    (ep : 0 < ε)
    (drop : mean (fun Q : Space P x y => Persist.countZ Q.val x y e A n) ≤
      mean (fun Q : Space P x y => Persist.countZ Q.val x y e A (n+1)) + 2*D/l)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ Batch.reference G D t)
    (mass : B.massRate L ≤ 100) (avg : B.walkRate (Batch.reference G D) ≤ 200) :
    let s := (G.deg x : ℝ) / D
    B.massRate L ≤ s*affine s B.meanZ - B.tf + err D A.card l ε - FailOmit.rate 3 200 D - 3/D := by
  intro s
  have cost := B.main (F:=fun Q => (B.q Q).fullTests ε) crit frame (by omega) hl drop
    (fun Q => (B.q Q).full_eligible ε) (fun Q => (B.q Q).full_within ε)
  have score := B.account crit frame hd hk hkε ll ep avg
  have coverage := B.coverage_full crit frame hd ep lp cap
  have mult := mul_le_mul_of_nonneg_left mass
    (show 0 ≤ Batch.factor D 0 by unfold Batch.factor; positivity)
  dsimp only at cost
  unfold err s
  linarith only [cost,score,coverage,mult]

end Large
end
end V6.FailWalk
