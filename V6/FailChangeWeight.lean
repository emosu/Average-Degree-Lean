import V6.FailPairWeighted
import V6.FailDrawLabels
import V6.FailDrawAverage
import V6.FailVariationBound

/-! An estimate for varying weights in the two-sweep lemma. Moving the
weight from the first to the second input costs one absolute difference,
since the second endpoint admits at most one inverse. -/
namespace V6.FailDraw
open Color Finset Loss FailWalk
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

section
variable {Ω J V L : Type} [Fintype Ω] [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V]
  (s : Sweep Ω J V) (T : Tests Ω J V L) (H : Ω → ℝ)

omit [Fintype Ω] [Fintype J] [DecidableEq J] in
theorem varying_point (cap : Capacity s T (fun _ => 1)) (Q : Ω)
    (i j : J) (ne : i ≠ j) :
    H Q * losses s T Q i j ≤
      spent₁ s T H (fun _ _ => 0) Q i j + spent₂ s T H (fun _ _ => 0) Q i j +
      |H Q-H (s.sw i Q)| := by
  have c := cost_one_order s T (fun _ => 1) (fun _ => zero_le_one) cap (s.sw i Q) j i ne.symm
  rw [one_mul,Equiv.symm_apply_apply] at c
  have b : ((secondLost s T Q i j).card:ℝ) ≤ 1 := by
    linarith only [c,linked_nonneg (s.a (s.sw i Q)) j i,
      Nat.cast_nonneg (α:=ℝ) (firstLost s T (s.sw i Q) j i).card]
  have u := mul_le_mul_of_nonneg_right (le_abs_self (H Q-H (s.sw i Q)))
    (Nat.cast_nonneg (α:=ℝ) (secondLost s T Q i j).card)
  simp only [losses,spent₁,spent₂,add_zero]
  linarith only [u,mul_le_mul_of_nonneg_left b (abs_nonneg (H Q-H (s.sw i Q)))]

theorem varying_total (hm : 2 ≤ Fintype.card J) (hp : ∀ Q, 0 ≤ H Q)
    (cap : Capacity s T (fun _ => 1)) :
    (∑ Q, pairMean fun i j => H Q * losses s T Q i j) ≤
      ∑ Q, (H Q*(1-pairMean (linked (s.a Q))) +
        (∑ i, |H Q-H (s.sw i Q)|)/d J) := by
  have le := sum_le_sum (s:=univ) fun Q _ =>
    pairMean_mono hm fun i j ne => varying_point s T H cap Q i j ne
  have tot := cost_total s T H (fun _ _ => 0) hm hp (fun _ _ => le_rfl) cap
  simp only [sum_const_zero,mul_zero,zero_div,add_zero] at tot
  rw [sum_add_distrib]
  simp_rw [pairMean_add (fun i j => spent₁ s T H (fun _ _ => 0) _ i j +
    spent₂ s T H (fun _ _ => 0) _ i j),first_mean hm] at le
  rw [sum_add_distrib] at le
  exact le.trans (add_le_add tot le_rfl)
end
end
end V6.FailDraw
