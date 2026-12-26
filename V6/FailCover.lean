import V6.FailCoverPoint

/-! Average the walk coverage over the actual space of colorings.
Every assignment of witnesses and the selection of failures may depend
on the sampled coloring. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

theorem smallNbr_eq (Q : Space P x y) (w : V) :
    Q.val.smallNbr x y w = P.smallNbr x y w := by
  have a : Q.val.aug x y = P.aug x y := by
    funext s t
    simp only [aug,Q.property.1]
  simp only [smallNbr,allNbr,Color.deg,a]

def remainder (D k : ℕ) : ℝ := smallPrice D k (99*(log D)^2) + (log D)^2

theorem rem_nonneg (D k : ℕ) : 0 ≤ remainder D k := by
  unfold remainder smallPrice
  positivity

theorem fee_mean (f : Frame G P x y) (hd : 2 ≤ D) (w : V) (k : ℕ) :
    mean (fun Q : Space P x y => fee Q.val x y w hd k) ≤ remainder D k := by
  have hp : (0:ℝ) < Fintype.card (Space P x y) := by exact_mod_cast Fintype.card_pos
  simp only [fee,smallNbr_eq]
  unfold mean
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hp.ne']
  exact add_le_add (small_price_mean f.B hd w k) le_rfl

theorem totalFee_mean (h : G.Critical D) (f : Frame G P x y) (hd : 2 ≤ D) (k : ℕ) :
    mean (fun Q : Space P x y => Data.totalFee G Q.val x y hd k) ≤
      (D:ℝ)^2 * remainder D k := by
  have pos := rem_nonneg D k
  unfold Data.totalFee
  rw [mean_finsum (G.N y) (fun Q : Space P x y => fun z => ∑ w ∈ G.N z, fee Q.val x y w hd k),
    sq,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap y)) (by positivity))
  rw [Graph.deg,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro z _
  rw [mean_finsum (G.N z) (fun Q : Space P x y => fun w => fee Q.val x y w hd k)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap z)) pos)
  rw [Graph.deg,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun w _ => fee_mean f hd w k

theorem mean_coverage (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (q : ∀ Q : Space P x y, Data G Q.val x y e fixed R l)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ))
    (hk : 3 + (if fixed then (P.missing x).card else 0) ≤ k) :
    (1-((k:ℝ)+10)/(log D)^2)*mean (fun Q => (q Q).mass L) ≤
      mean (fun Q => FailWalk.testCount (q Q).charged) +
      mean (fun Q => (q Q).pickedCost L) +
      (D:ℝ)^2*(smallPrice D k (99*(log D)^2) + (log D)^2) := by
  have size (Q : Space P x y) : 3 + (if fixed then (Q.val.missing x).card else 0) ≤ k := by
    rw [DCount.space_A]
    exact hk
  have pre := div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) fun Q _ => (q Q).point_bound hd lp cap (size Q))
    (Nat.cast_nonneg (Fintype.card (Space P x y)))
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,mul_div_assoc,add_div,add_div] at pre
  exact pre.trans (add_le_add le_rfl (totalFee_mean h f (by omega) k))

end
end V6.FailCover
