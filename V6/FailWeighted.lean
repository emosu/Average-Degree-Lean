import V6.FailNet
import V6.FailFirst
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]
variable {G : Graph V} {S : Finset V} {R : Fin D → V → Finset (V × V)}

/-- The signed first-stage charge. The allowed walks and their labels
can be chosen after observing the coloring. -/
def netCharge (P : Color V D) (x : V) (A : Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) (s z : ℝ) :=
  ∑ ξ, ∑ t, ((R ξ t).card:ℝ) *
    ((1+tilt s z)*freq (P.pathRecord x A ξ) t - tilt s z)

theorem weighted_first (crit : G.Critical D) (ok : within G S R)
    (fail : Fails P x y η false A I Z W) (ha : 2 ≤ A.card)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (sz : S.card ≤ D) :
    let z := S.card/(D:ℝ)
    let T := C (P.pathRecord x A)/(D:ℝ)
    let T_f := (P.forcedSet false A Z W).card/(D:ℝ)
    netCharge P x A R s z / (D:ℝ)^3 + affine s z*(s-T) ≤
      s * affine s z - T_f + 3*affine s z/A.card := by
  intro z T T_f
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((crit.deg_pos x).trans_le (crit.cap x))
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := (div_le_one dp).mpr (Nat.cast_le.mpr sz)
  have hp := net_palette fail ha hs hs' hz hz'
  have sc : (S.card:ℝ)*(D:ℝ) = (D:ℝ)^2*z := by unfold z; field_simp; ring
  have upper : netCharge P x A R s z ≤
      (D:ℝ)^2 * ∑ ξ, z * (∑ t, net s z (freq (P.pathRecord x A ξ) t)) := by
    rw [mul_sum]
    refine sum_le_sum fun ξ _ => ?_
    rw [← mul_assoc,← sc,mul_sum]
    refine sum_le_sum fun t _ => ?_
    have pos : 0 ≤ net s z (freq (P.pathRecord x A ξ) t) := le_max_left _ _
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (test_cap crit ok ξ t) pos)
  have cmp : netCharge P x A R s z / (D:ℝ)^3 ≤
      affine s z * (T - T_f) + z * T_f + 3*affine s z/A.card := by
    rw [div_le_iff₀ (by positivity : 0 < (D:ℝ)^3)]
    refine upper.trans ((mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq ?_)
    unfold T T_f
    field_simp
    <;> ring
  have pp : 0 ≤ T_f := by unfold T_f; positivity
  linarith only [cmp,mul_le_mul_of_nonneg_right (affine_lower hs hz) pp]

end
end V6.FailWalk