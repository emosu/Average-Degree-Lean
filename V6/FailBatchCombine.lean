import V6.FailBatchSplit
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
open DCount Persist
variable {e : Fin D} {l n : ℕ}
  {F : Space P x y → Fin D → V → Finset (V × V)}
  {wit : Space P x y → V → Finset (Fin D)}
  {α : ℝ}
open Graph Graph.Chain FailCover FailOmit
set_option maxHeartbeats 2400000
namespace Batch
variable (B : Batch G P x y e A I n) {L : V → ℝ} {K : ℝ}

def envelope (α t q : ℝ) :=
  (α*(3-α)+(2-Weights.ω t)/Weights.R₀ t)*(1-q)+Weights.B t/Weights.R₀ t

def walkPay (G : Graph V) (P : Color V D) (x y : V) (e : Fin D) (A I : Finset (Fin D))
    (n : ℕ) (L : V → ℝ) (p : ℕ → ℝ) :=
  mean (fun Q : Space P x y => ∑ z ∈ fixedZ Q.val x y e A I n,
    (T2 G D L z + p (G.p D z))) / D

theorem pay_le (frame : Frame G P x y) (hd : 2 ≤ D) (hm : 11 ≤ I.card)
    (good : (∑ v ∈ P.allNbr x y y, ((D - P.deg x y v : ℕ) : ℝ)) ≤ (D:ℝ)*Real.log D)
    (L : V → ℝ) (p : ℕ → ℝ) (hp : ∀ u, p u ≤ u) :
    walkPay G P x y e A I n L p ≤ B.walkRate L + (B.tf + priceError D A.card) := by
  have a := price_mass frame.B hd good B.ha hm B.fw frame
  rw [mean_div] at a
  unfold walkPay walkRate
  simp_rw [B.SZ_eq, sum_add_distrib]
  have m : mean (fun Q : Space P x y => ∑ z ∈ fixedZ Q.val x y e A I n, p (G.p D z)) ≤
      mean (fun Q : Space P x y => ∑ z ∈ fixedZ Q.val x y e A I n, (G.p D z:ℝ)) :=
    div_le_div_of_nonneg_right (sum_le_sum fun _ _ => sum_le_sum fun _ _ => hp _) (Nat.cast_nonneg _)
  unfold mean
  rw [sum_add_distrib,add_div,add_div]
  exact add_le_add le_rfl ((div_le_div_of_nonneg_right m (Nat.cast_nonneg _)).trans a)

include B in
theorem combine (crit : G.Critical D) (frame : Frame G P x y) (hd : 64 ≤ D)
    (hr : 0 < cutoff D) (small : 2*cutoff D*((D:ℝ)^(2/3:ℝ)+2) ≤ D)
    (sub : I ⊆ A) (res : (A \ I).card = 3) (hm : 11 ≤ I.card)
    (good : (∑ v ∈ P.allNbr x y y, ((D - P.deg x y v : ℕ) : ℝ)) ≤ (D:ℝ)*Real.log D)
    (hl : 0 < l) (drop : mean (fun q : Space P x y => prev q.val x y e A I n) ≤
      mean (fun q : Space P x y => prev q.val x y e A I (n+1)) + 2*D/l)
    (h₁ : factor D A.card ≤ 1/4) (h₂ : coverFee D A.card ≤ 1)
    (h₃ : remainder D A.card 52 ≤ 1)
    (hn : 0 ≤ α) (hu : α ≤ 1/2) (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ reference G D t)
    (lb : ∀ t, L t ≤ α*D) (p : ℕ → ℝ) (hp : ∀ u, p u ≤ u) :
    walkPay G P x y e A I n L p ≤
      envelope α (param I) (qRate P x y e A I n) + error D A.card l := by
  have bounds := B.uniform_bound crit frame hd hr small sub res hm good hl drop h₁ h₂ h₃
  have walk := B.walk_mean crit frame hd hr small res hm good hn lp cap lb bounds.2
  have mass := B.mass_cover crit frame hd hn lp cap lb
  have t := B.tests_net crit frame sub hm hl drop
  have pay := B.pay_le frame (by omega) hm good L p hp
  have m := mul_le_mul_of_nonneg_left ((B.mass_mono cap).trans bounds.1)
    (factor_nn D A.card)
  have mp : 11 ≤ (I.card:ℝ) := by exact_mod_cast hm
  have test := Weights.pair_tests _ mp
  have nr : 0 ≤ Weights.R₀ (param I) := le_trans (by norm_num : (0:ℝ) ≤ 1/3) test.1
  have nw : 0 ≤ 2 - Weights.ω (param I) := sub_nonneg.mpr (test.2.2.1.trans (by norm_num))
  have cq := mul_le_mul_of_nonneg_left (B.μ_q (by omega : 0 < D))
    (add_nonneg (mul_nonneg hn (by linarith : 0 ≤ 3-α)) (div_nonneg nw nr))
  rw [show coeff true α = α*(1-α) from if_pos ⟨rfl,hu⟩] at walk
  unfold envelope error
  linarith only [walk,mass,t,pay,m,cq]

end Batch

end
end V6.FailWalk