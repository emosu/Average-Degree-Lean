import V6.FailBatchPoint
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

def remainder (D k : ℕ) (K : ℝ) :=
  ((k:ℝ)+1)/D + (1+priceError D k)/D + 3*reserveRate K (cutoff D) D +
    FailOmit.rate (3+k) K D

theorem walk_mean (crit : G.Critical D) (frame : Frame G P x y) (hd : 64 ≤ D)
    (hr : 0 < cutoff D) (small : 2*cutoff D*((D:ℝ)^(2/3:ℝ)+2) ≤ D)
    (res : (A \ I).card = 3) (hm : 11 ≤ I.card)
    (good : (∑ v ∈ P.allNbr x y y, ((D - P.deg x y v : ℕ) : ℝ)) ≤ (D:ℝ)*Real.log D)
    (hn : 0 ≤ α) (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ reference G D t)
    (lb : ∀ t, L t ≤ α*D) (avg : B.walkRate (reference G D) ≤ K) :
    B.walkRate L ≤ B.massRate L + coeff true α * B.meanZ + remainder D A.card K := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have s : mean B.deficits ≤ 1 + priceError D A.card := by
    have q := price_mass frame.B (by omega) good B.ha hm B.fw frame
    unfold deficits
    simp_rw [B.SZ_eq]
    exact q.trans (add_le_add (B.controls crit).2.2.2 le_rfl)
  obtain ⟨u,v⟩ := B.rate_controls crit frame hd hr small res lp cap avg
  have m := div_le_div_of_nonneg_right (sum_le_sum (s:=univ)
    fun Q _ => B.walk_point crit frame Q hn lp cap lb)
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Space P x y)))
  have pos : (Fintype.card (Space P x y):ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul,card_univ,← mul_sum,add_div,add_div,add_div,add_div,add_div,
    mul_div_cancel_left₀ _ pos] at m
  have p : B.walkRate L ≤ B.massRate L + coeff true α*B.meanZ +
      ((A.card:ℝ)+1)/D + mean B.deficits/D + mean (B.reserveFee L) + mean B.adaptiveFee := by
    unfold walkRate massRate meanZ mean
    simp only [← sum_div] at m ⊢
    refine (le_of_eq ?_).trans (m.trans_eq ?_)
    · rw [div_right_comm]
    · ring
  refine p.trans ?_
  unfold remainder
  rw [← add_assoc,← add_assoc,← add_assoc]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (div_le_div_of_nonneg_right s dp.le)) u) v

end Batch

end
end V6.FailWalk