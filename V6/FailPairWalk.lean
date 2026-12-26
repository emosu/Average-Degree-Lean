import V6.FailPairOrders

/-! Reassemble the three per-pair inequalities at each allowed walk,
then sum over all the walks having the same missing label and terminal. -/
namespace V6.FailWalk
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t u : V}
    {d i η : Fin D} {A I : Finset (Fin D)}
    {Z S : Finset V} {W : V → Finset (Fin D)}
    {G : Graph V} {R : Fin D → V → Finset (V × V)} {r b ω : ℝ}
open Row DCount
variable {z w : V} {β g j : Fin D} {p : V × V}

theorem row_cost_le (hm : 11 ≤ (I.card:ℝ)) (tx : t ≠ x) (og : g ∉ P.missing x) :
    rate I (third P x p.2 t I g d (actual_open P x p.1 p.2 t β g d)) ≤
      rowCost P x (P.missing x) I d t p := by
  let U := third P x p.2 t I g d (actual_open P x p.1 p.2 t β g d)
  have spec (k) (hk : k ∈ U) : β ∉ P.missing x ∧ k ∈ lostRow P x t I g d β p := by
    obtain ⟨hd,_,_,late⟩ := mem_filter.mp hk
    obtain ⟨b,loss⟩ := not_not.mp (show ¬ ¬ (_ ∧ _) from late)
    exact ⟨b,mem_filter.mpr ⟨hd,tx,loss⟩⟩
  unfold rowCost
  refine le_trans ?_ (single_le_sum
    (fun _ _ => sum_nonneg fun _ _ => rate_nonneg hm _) (mem_compl.mpr og))
  by_cases ex : U.Nonempty
  · obtain ⟨k,hk⟩ := ex
    refine le_trans ?_ (single_le_sum
      (fun _ _ => rate_nonneg hm _) (mem_compl.mpr (spec k hk).1))
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card fun m h => (spec m h).2))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  change rate I U ≤ _
  rw [not_nonempty_iff_eq_empty.mp ex]
  simpa [rate] using (sum_nonneg (s:=(P.missing x)ᶜ) fun c _ =>
    rate_nonneg hm (lostRow P x t I g d c p))

theorem point_cost_le (fail : Fails P x y η true A I Z W)
    (hm : 11 ≤ (I.card:ℝ)) (test : Weights.PairTests I.card r b ω)
    (h : Allowed P x I d t p) :
    r ≤ (1-ω)*f₁ P x A I d t +
      tableCost P x A I d t p + b*rowCost P x A I d t p +
      credit I.card (first P x t I d).card b (d ∈ P.forcedSet true A Z W) := by
  obtain ⟨g,β,ed,out,og,md,ch⟩ := h
  have ins : I ⊆ P.missing x := fail.inside ▸ fail.subset
  have tx : t ≠ x := by rintro rfl; exact out (mem_missing.mpr md)
  rw [first_frequency fail.subset fail.inside]
  refine (fixed_total_credit fail hm test ch).trans ?_
  rw [fail.inside]
  exact add_le_add (add_le_add (add_le_add le_rfl (table_cost_le hm ins ed md out og))
    (mul_le_mul_of_nonneg_left (row_cost_le hm tx og) (b_nonneg hm test))) le_rfl

def testCount (R : Fin D → V → Finset (V × V)) : ℝ :=
  ∑ d, ∑ t, ((R d t).card:ℝ)

def testSum (A : Finset (Fin D)) (R : Fin D → V → Finset (V × V))
    (k : Fin D → V → V × V → ℝ) :=
  ∑ d ∈ Aᶜ, ∑ t, ∑ p ∈ R d t, k d t p

theorem raw_total (fail : Fails P x y η true A I Z W)
    (hm : 11 ≤ (I.card:ℝ)) (test : Weights.PairTests I.card r b ω)
    (ok : ∀ d t, ∀ p ∈ R d t, Allowed P x I d t p) :
    r*testCount R ≤
      (1-ω)*(∑ d, ∑ t, ((R d t).card:ℝ)*f₁ P x A I d t) +
      testSum A R (tableCost P x A I) + b*testSum A R (rowCost P x A I) +
      creditBill P x A I Z W R b := by
  have full (k : Fin D → V → V × V → ℝ) :
      testSum A R k = ∑ d, ∑ t, ∑ p ∈ R d t, k d t p := by
    apply sum_subset (subset_univ _)
    intro c _ hc
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro q hq
    obtain ⟨_,_,_,out,_⟩ := ok c u q hq
    exact (hc (mem_compl.mpr (fail.inside.symm ▸ out))).elim
  rw [full,full,creditBill,testCount,mul_sum,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h := sum_le_sum fun p hp => point_cost_le fail hm test (ok d t p hp)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,← mul_sum] at h
  linarith only [h]

end
end V6.FailWalk
