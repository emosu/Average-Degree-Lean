import V6.FailFixedLimits
import V6.FailCoverHitMean
import V6.FailLarge

/-! Choose the accuracy first, then the common thresholds on degree
and palette size. Neither threshold depends on the graph. -/
namespace V6.FailWalk.Large
open Filter Real FailOmit FailCover
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

def err (D k l : ℕ) (ε : ℝ) :=
  1000/(k:ℝ) + 120/l + 96/Real.sqrt D +
    4*(familyRate ⌈24/((ε/2)/2)^6⌉₊ 200 D + 2*ε + 800/ε/k) +
    2*ε + 14/D + Batch.coverFee D 0 + 100*Batch.factor D 0 + FailOmit.rate 3 200 D + 3/D

private def residual (ε : ℝ) (D : ℕ) :=
  120/cutoff D + 96/Real.sqrt D + 4*familyRate ⌈24/((ε/2)/2)^6⌉₊ 200 D +
    17/(D:ℝ) + Batch.coverFee D 0 + 100*Batch.factor D 0 + FailOmit.rate 3 200 D

private theorem natural_top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem residual_zero (ε : ℝ) : Tendsto (residual ε) atTop (𝓝 0) := by
  have root : Tendsto (fun D : ℕ => Real.sqrt D) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [natural_top.eventually_ge_atTop (b^2)] with D h
    exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b).symm.le.trans (sqrt_le_sqrt h))
  have a := (cutoff_top.inv_tendsto_atTop.const_mul 120).add
    (root.inv_tendsto_atTop.const_mul 96)
  have b := (a.add ((familyRate_zero ⌈24/((ε/2)/2)^6⌉₊ 200).const_mul 4)).add
    (natural_top.inv_tendsto_atTop.const_mul 17)
  have c := ((b.add (Batch.cover_zero 0)).add ((Batch.factor_zero 0).const_mul 100)).add
    (rate_zero 3 200)
  simpa only [residual,div_eq_mul_inv,Pi.inv_apply,mul_zero,add_zero] using c

theorem eventually_err {δ : ℝ} (dp : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ D k : ℕ, N ≤ D → N ≤ k →
      64 ≤ D ∧ 200 ≤ k ∧ 271 ≤ ε*k ∧ 80 ≤ ⌊Real.log D⌋₊ ∧
      Batch.factor D 0 ≤ 1/4 ∧ Batch.coverFee D 0 ≤ 1 ∧ FailOmit.rate 3 200 D ≤ 1 ∧
      err D k ⌊Real.log D⌋₊ ε ≤ δ := by
  let ε := δ/30
  have ep : 0 < ε := by unfold ε; positivity
  have upper : Tendsto (fun k : ℕ => (1000+4*(800/ε))/(k:ℝ)) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero] using
      natural_top.inv_tendsto_atTop.const_mul (1000+4*(800/ε))
  have ev : ∀ᶠ n : ℕ in atTop, 200 ≤ n ∧ 271 ≤ ε*n ∧ 80 ≤ ⌊Real.log n⌋₊ ∧
      Batch.factor n 0 ≤ 1/4 ∧ Batch.coverFee n 0 ≤ 1 ∧ FailOmit.rate 3 200 n ≤ 1 ∧
      residual ε n < δ/3 ∧ (1000+4*(800/ε))/(n:ℝ) < δ/3 := by
    have du : 0 < δ/3 := by positivity
    filter_upwards [eventually_ge_atTop 200,natural_top.eventually_ge_atTop (271/ε),
      cutoff_top.eventually_ge_atTop 80,
      (Batch.factor_zero 0).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
      (Batch.cover_zero 0).eventually (gt_mem_nhds zero_lt_one),
      (rate_zero 3 200).eventually (gt_mem_nhds zero_lt_one),
      (residual_zero ε).eventually (gt_mem_nhds du),
      upper.eventually (gt_mem_nhds du)] with n hn high cut a b c u v
    have size : 271 ≤ ε*n := by rw [mul_comm]; exact (div_le_iff₀ ep).mp high
    unfold cutoff at cut
    exact ⟨hn,size,by exact_mod_cast cut,le_of_lt a,le_of_lt b,le_of_lt c,u,v⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  refine ⟨ε,ep,N,?_⟩
  intro D k hd hk
  obtain ⟨d,_,cut,a,b,c,u,_⟩ := hN D hd
  obtain ⟨k0,ke,_,_,_,_,_,v⟩ := hN k hk
  refine ⟨by omega,k0,ke,cut,a,b,c,?_⟩
  calc
    _ = residual ε D + (1000+4*(800/ε))/(k:ℝ) + 10*ε := by
      unfold err residual cutoff
      ring
    _ ≤ δ := by unfold ε at *; linarith only [u,v]

end
end V6.FailWalk.Large
