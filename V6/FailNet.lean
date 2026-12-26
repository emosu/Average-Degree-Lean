import V6.FailFrequency
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]

theorem net_one (fail : Fails P x y η false A I Z W) (ha : 2 ≤ A.card)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) (ξ : Fin D) :
    let a := P.pathRecord x A ξ
    z * (∑ t, net s z (freq a t)) ≤
      affine s z * pairMean (linked a) + 3*affine s z/d ↥A +
        (z-affine s z) * (if ξ ∈ P.forcedSet false A Z W then 1 else 0) := by
  intro a
  have hA : 2 ≤ Fintype.card ↥A := by rwa [Fintype.card_coe]
  have bp : 0 ≤ affine s z := le_trans (by positivity) (affine_lower hs hz)
  have hc := mul_le_mul_of_nonneg_left (freq_squares hA a) bp
  have pos : 0 ≤ affine s z/d ↥A := div_nonneg bp (by unfold d; positivity)
  rw [mul_add,← mul_div_assoc,mul_one] at hc
  by_cases h : ξ ∈ P.forcedSet false A Z W
  · rw [if_pos h,mul_one]
    have high := mul_le_mul_of_nonneg_left (forced_high fail ha h) bp
    rw [mul_sub,← mul_div_assoc,mul_one] at high
    have small : (∑ t, net s z (freq a t)) ≤ 1 :=
      (sum_le_sum (fun t _ => net_le hs hz (freq_pos a t) (freq_cap a t))).trans (total_freq a)
    change _ ≤ affine s z * ∑ t, freq a t ^ 2 at high
    simp only [div_eq_mul_inv] at high hc ⊢
    linarith only [hc,high,mul_le_mul_of_nonneg_left small hz]
  · rw [if_neg h,mul_zero,add_zero]
    have bound := sum_le_sum (s:=univ) fun t _ => net_square hs hs' hz hz' (freq a t)
    rw [← mul_sum,← mul_sum] at bound
    refine bound.trans (hc.trans ?_)
    rw [mul_div_assoc]; linarith

theorem net_palette (fail : Fails P x y η false A I Z W) (ha : 2 ≤ A.card)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∑ ξ, z * (∑ t, net s z (freq (P.pathRecord x A ξ) t)) ≤
      affine s z * (C (P.pathRecord x A) - (P.forcedSet false A Z W).card) +
      z * (P.forcedSet false A Z W).card + D*(3*affine s z/(A.card:ℝ)) := by
  have u := sum_le_sum (s:=univ) (fun ξ _ => net_one fail ha hs hs' hz hz' ξ)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,← mul_sum,← mul_sum,sum_boole,filter_mem_eq_inter,univ_inter] at u
  rw [C_sum,← mul_sum]
  simp only [d,Fintype.card_coe] at u
  linarith only [u]

end
end V6.FailWalk