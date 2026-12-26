import V6.FailCoverLarge

/-! Cover all small ends. The special terminal y is paid for once on
each row. Other direct tests have only the common label exclusions. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

def fee (P : Color V D) (x y w : V) (hd : 2 ≤ D) (k : ℕ) :=
  smallPrice D k (P.maxMiss (P.smallNbr x y w) hd) + (log D)^2

theorem fee_pos (P : Color V D) (x y w : V) (hd : 2 ≤ D) (k : ℕ) :
    0 ≤ fee P x y w hd k := by
  have pos := Joint.Plan.max_nn P (P.smallNbr x y w) hd
  unfold fee smallPrice
  positivity

namespace Data
variable (q : Data G P x y e fixed R l)

def small (z w : V) := (q.ends z w).filter fun t => ¬ (log D)^2 < (G.p D t:ℝ)

theorem small_sub (z w : V) :
    (q.small z w).erase y ⊆ P.smallNbr x y w := by
  intro t ht
  obtain ⟨ty,ht⟩ := mem_erase.mp ht
  obtain ⟨ht,le⟩ := mem_filter.mp ht
  have xt := (live_info ht).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    (q.frame.E w t).mpr (mem_N.mp (mem_filter.mp ht).1),xt.symm,ty⟩,?_⟩
  rw [q.frame.deg]
  exact le_of_not_gt le

include q in
theorem cap_missing (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ)) (t : V) :
    L t ≤ (((P.missing t).card-1:ℕ):ℝ) :=
  (cap t).trans (Nat.cast_le.mpr (Nat.sub_le_sub_right (Joint.deficit q.frame t) 1))

theorem small_le (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ))
    (ht : t ∈ q.small z w) : L t ≤ (log D)^2 :=
  (cap t).trans ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (le_of_not_gt (mem_filter.mp ht).2))

theorem small_ordinary (hd : 2 ≤ D) (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ))
    (hz : z ∈ q.S) (hk : (q.omitSet z).card ≤ k) (w : V) :
    (∑ t ∈ (q.small z w).erase y, L t) ≤
      (∑ t ∈ (q.small z w).erase y, ((q.labels z w t).card:ℝ)) +
      smallPrice D k (P.maxMiss (P.smallNbr x y w) hd) := by
  let X := (q.small z w).erase y
  let M := P.maxMiss (P.smallNbr x y w) hd
  have pos : 0 ≤ M := Joint.Plan.max_nn _ _ hd
  by_cases init : w = x ∨ w = y
  · have per (t) (_ : t ∈ X) :
        L t ≤ ((q.labels z w t).card:ℝ) + (P.missing t ∩ q.omitSet z).card := by
      refine (q.cap_missing cap t).trans ?_
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr ((Nat.sub_le _ _).trans
        (q.direct_size (init.imp_right (fun a => Or.inl a))))
    have le := sum_le_sum per
    rw [sum_add_distrib] at le
    refine le.trans (add_le_add le_rfl
      ((Joint.Eta.count P X _ (q.small_sub z w) (q.omitSet z) hd).trans ?_))
    have ub : ((q.omitSet z).card:ℝ) ≤ (k:ℝ)+6 :=
      (Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right (by norm_num))
    exact (mul_le_mul_of_nonneg_right ub pos).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))
  have np : 0 ≤ smallPrice D k M := by unfold smallPrice; positivity
  by_cases non : X.Nonempty
  · obtain ⟨t,ht⟩ := non
    have b := q.base hz (Ne.symm (not_or.mp init).1) (Ne.symm (not_or.mp init).2)
      (mem_filter.mp (mem_erase.mp ht).2).1
    have u := b.select_small hd (q.small_sub z w) hk (fun t => edgeLabel P w t e)
      (fun t h => live_terminal (mem_filter.mp (mem_erase.mp h).2).1 (Ne.symm (mem_erase.mp h).1))
      L (fun t h => q.small_le cap (mem_erase.mp h).2) (fun t _ => q.cap_missing cap t)
    refine u.trans_eq (congrArg (· + smallPrice D k M) (sum_congr rfl ?_))
    intro v hv
    have n : ¬ (w=x ∨ w=y ∨ v=y) := by have := (mem_erase.mp hv).1; tauto
    rw [labels,if_neg n]
  change (∑ t ∈ X, L t) ≤ (∑ t ∈ X, ((q.labels z w t).card:ℝ)) + smallPrice D k M
  rw [not_nonempty_iff_eq_empty.mp non,sum_empty,sum_empty,zero_add]
  exact np

theorem small_bound (hd : 2 ≤ D) (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ))
    (hz : z ∈ q.S) (hk : (q.omitSet z).card ≤ k) (w : V) :
    (∑ t ∈ q.small z w, L t) ≤
      (∑ t ∈ q.small z w, ((q.labels z w t).card:ℝ)) + fee P x y w hd k := by
  have u : (∑ t ∈ q.small z w, L t) ≤ (∑ t ∈ (q.small z w).erase y, L t) + (log D)^2 := by
    by_cases hy : y ∈ q.small z w
    · exact le_trans (le_of_eq (sum_erase_add _ _ hy).symm)
        (add_le_add le_rfl (q.small_le cap hy))
    rw [erase_eq_of_not_mem hy]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [fee,← add_assoc]
  refine u.trans (add_le_add ((q.small_ordinary hd cap hz hk w).trans (add_le_add ?_ le_rfl)) le_rfl)
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)

end Data
end
end V6.FailCover
