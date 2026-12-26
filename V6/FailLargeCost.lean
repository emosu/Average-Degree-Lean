import V6.FailLarge

/-! Normalizing the unbounded counts on both starting sets. -/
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

theorem affine_upper {s z : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (hz : 0 ≤ z) (hv : z ≤ 1) :
    affine s z ≤ 4 := by
  rw [affine_eq hs hz]
  have h : s*tilt s z ≤ 1 := (mul_le_mul hu (FailDraw.tilt_one hs hz)
    (tilt_nonneg hs hz) zero_le_one).trans_eq (one_mul _)
  have b := mul_le_mul (show 1+z ≤ 2 by linarith) (show 1+s*tilt s z ≤ 2 by linarith)
    (add_nonneg zero_le_one (mul_nonneg hs (tilt_nonneg hs hz))) (by norm_num : (0:ℝ) ≤ 2)
  exact b.trans_eq (by norm_num)

theorem clear_factor {s z t k c w L r : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (hz : 0 ≤ z) (hv : z ≤ 1) (ht : 0 ≤ t) (hk : 136 ≤ k) (hw : 0 ≤ w)
    (hl : 0 ≤ L) (hr : 0 ≤ r)
    (bound : (1-68/k)*c ≤ s*affine s z - t + 3*affine s z/k +
      12*(4/L+4/k+4/r)+12/L + 2*w) :
    c ≤ s*affine s z - t + 1000/k + 120/L + 96/r + 4*w := by
  have kp : 0 < k := by linarith
  have hsa := affine_upper hs hu hz hv
  have sa : s*affine s z - t ≤ 4 := by
    linarith only [ht, (mul_le_mul_of_nonneg_left hsa hs),hu]
  have f : 1/2 ≤ 1-68/k := by
    have u : 68/k ≤ 1/2 := (div_le_iff₀ kp).mpr (by linarith)
    linarith
  have g : (1-68/k)*(s*affine s z - t) ≥ (s*affine s z - t) - 272/k := by
    have t' := mul_le_mul_of_nonneg_left sa (by positivity : (0:ℝ) ≤ 68/k)
    rw [sub_mul,one_mul]
    apply sub_le_sub_left
    exact t'.trans_eq (by ring)
  have a : 3*affine s z/k ≤ 12/k := div_le_div_of_nonneg_right (by linarith) kp.le
  have e := mul_le_mul_of_nonneg_right f (show 0 ≤ 1000/k + 120/L + 96/r + 4*w by positivity)
  have gt : (1-68/k)*c ≤ (1-68/k)*(s*affine s z - t + 1000/k + 120/L + 96/r + 4*w) := by
    have pos : (0:ℝ) ≤ 1/k := by positivity
    simp only [div_eq_mul_inv] at bound g a e pos ⊢
    linarith only [bound,g,a,e,pos]
  exact le_of_mul_le_mul_left gt (by linarith : 0 < 1-68/k)

theorem restore_nonneg (hk : 2 ≤ A.card) : 0 ≤ B.restore F := by
  unfold restore mean FailDraw.restoreCount
  refine div_nonneg (div_nonneg (sum_nonneg fun Q _ => sum_nonneg fun d _ =>
    sum_nonneg fun t _ => sum_nonneg fun p _ => ?_) (Nat.cast_nonneg _)) (by positivity)
  apply FailDraw.avg_nonneg (by rwa [B.first_set])
  intro i _ j _
  unfold FailDraw.restorePrice
  split <;> norm_num

theorem restore_zero
    (ok : ∀ Q d t, ∀ p ∈ F Q d t, FailDraw.Allowed Q.val x y e n d t p) :
    B.restore F = 0 := by
  have h (Q d t p) (hp : p ∈ F Q d t) :
      FailDraw.avg (Q.val.missing x) (FailDraw.restorePrice Q.val x y e n (B.chosen Q) d t p) = 0 := by
    simp [FailDraw.avg,FailDraw.restorePrice,ok Q d t p hp]
  have zero (Q : Space P x y) : FailDraw.restoreCount Q.val x y e n (B.chosen Q) (F Q) = 0 :=
    sum_eq_zero fun d _ => sum_eq_zero fun t _ => sum_eq_zero (h Q d t)
  simp [restore,mean,zero]

theorem raw (crit : G.Critical D) (blank : P.Blank x y) (hk : 2 ≤ A.card)
    (os : (Aᶜ.card:ℝ) ≤ s*D) (hs : 0 ≤ s) (hu : s ≤ 1) (hl : 0 < l)
    (drop : mean (fun Q : Space P x y => Persist.countZ Q.val x y e A n) ≤
      mean (fun Q : Space P x y => Persist.countZ Q.val x y e A (n+1)) + 2*D/l)
    (ok : ∀ Q d t, ∀ p ∈ F Q d t, FailDraw.Eligible Q.val x y e n (B.chosen Q) d t p)
    (ctx : ∀ Q, within G (B.SZ Q) (F Q)) :
    (1-68/A.card)*B.cost F ≤ s*affine s B.meanZ - B.tf + 3*affine s B.meanZ/A.card +
      12*(4/l+4/(A.card:ℝ)+4/Real.sqrt D)+12/l + 2*B.restore F := by
  by_cases m : marks = true
  · rw [B.meanZ_marks blank m]
    have w (Q) : within G (Q.val.marks x y) (F Q) := by
      have b := ctx Q
      rwa [B.SZ_eq,if_pos m] at b
    have u := FailDraw.expected_marks_extra crit blank B.ha hk os hs hu ok w B.fw
    exact u.trans (add_le_add (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) le_rfl)
  · have w (Q) : within G (Q.val.failures x y e false A A (n+1)) (F Q) := by
      have b := ctx Q
      rwa [B.SZ_eq,if_neg m] at b
    simp_rw [meanZ,B.SZ_eq,if_neg m]
    exact FailDraw.expected_tests_extra crit blank B.ha hk os hs hu hl drop ok w B.fw

end Large
end
end V6.FailWalk
