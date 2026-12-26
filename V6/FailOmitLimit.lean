import V6.FailOmit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A uniform scalar remainder when the average of J over the failures,
divided by D, is bounded independently of the coloring space. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}

open Filter
open scoped Topology

def rate (B : ℕ) (K : ℝ) (D : ℕ) : ℝ :=
  (B:ℝ)*(K/((log D)^2-1) + ((D:ℝ)^(2/3:ℝ)+(log D)^2)/D + 768^24/(D:ℝ)^6)

theorem adaptive_bounded (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (L : V → ℝ) (lp : ∀ t, 0 ≤ L t)
    (lg : ∀ t, (log D)^2 < (G.p D t:ℝ) → (log D)^2-1 ≤ L t)
    (S : Space P x y → Finset V) (F : Space P x y → V → Finset (Fin D)) (B : ℕ)
    (sub : ∀ Q, S Q ⊆ G.N y) (sz : ∀ Q, ∀ u ∈ S Q, (F Q u).card ≤ B) {K : ℝ}
    (avg : mean (fun Q => ∑ u ∈ S Q, DCount.T2 G D L u) / D ≤ K) :
    mean (fun Q => charge G Q.val (S Q) (F Q)) / (D:ℝ)^3 ≤ rate B K D := by
  refine (adaptive_normalized h f hd L lp lg S F B sub sz).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (div_le_div_of_nonneg_right avg (sub_nonneg.mpr (log_sq_one hd).le)) le_rfl) le_rfl)
    (Nat.cast_nonneg B)

theorem rate_zero (B : ℕ) (K : ℝ) : Tendsto (rate B K) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => (log n)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_log_atTop.comp hn)
  have hd : Tendsto (fun n : ℕ => (log n)^2-1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hl.eventually_ge_atTop (b+1)] with n h
    exact le_sub_iff_add_le.mpr h
  have h6 : Tendsto (fun n : ℕ => (n:ℝ)^6) atTop atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp hn
  have h2 : Tendsto (fun n : ℕ => (log n)^2 / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,rpow_natCast,rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (↑(2:ℕ)) one_pos).tendsto_div_nhds_zero.comp hn
  have hp : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) / n) atTop (𝓝 0) := by
    have neg := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp hn
    refine neg.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with n h
    change (n:ℝ)^(-(1/3:ℝ)) = _
    rw [show -(1/3:ℝ)=2/3-1 by norm_num,rpow_sub h,rpow_one]
  have a := hd.inv_tendsto_atTop.const_mul K
  have b := h6.inv_tendsto_atTop.const_mul ((768:ℝ)^24)
  unfold rate
  simpa only [mul_zero,add_zero,Pi.inv_apply,div_eq_mul_inv,add_mul] using
    ((a.add (hp.add h2)).add b).const_mul (B:ℝ)

end
end V6.FailOmit
