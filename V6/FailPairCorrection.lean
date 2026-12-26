import V6.FailPairLink

/-! The correction for f = M − 1 charges exactly one terminal of each
exceptional outside color. The forced terms have unit linked mass. -/
namespace V6.FailWalk
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t u : V}
    {d i η : Fin D} {A I : Finset (Fin D)}
    {Z S : Finset V} {W : V → Finset (Fin D)}
    {G : Graph V} {R : Fin D → V → Finset (V × V)} {r b ω : ℝ}

omit [Fintype V] in
theorem penultimate_unique (hm : 11 ≤ I.card)
    (ht : (first P x t I d).card+1 = I.card)
    (hu : (first P x u I d).card+1 = I.card) : t = u := by
  by_contra ne
  have ds : Disjoint (first P x t I d) (first P x u I d) :=
    disjoint_left.mpr fun _ i j =>
      ne (Option.some.inj ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2))
  have c := card_le_card (union_subset (first_sub P x t I d) (first_sub P x u I d))
  rw [card_union_of_disjoint ds] at c
  omega

theorem penultimate_sum (sub : I ⊆ A) (inside : A = P.missing x)
    (hm : 11 ≤ I.card) (d : Fin D) :
    (∑ t, if ((first P x t I d).card:ℝ)+1 = I.card then 2/(I.card:ℝ) else 0) =
      (2/(I.card:ℝ))*(if d ∈ penultimate P x A I then 1 else 0) := by
  by_cases h : d ∈ penultimate P x A I
  · obtain ⟨u,hu⟩ := (mem_filter.mp h).2
    rw [if_pos h,mul_one,sum_eq_single_of_mem u (mem_univ _)]
    · rw [if_pos (by exact_mod_cast hu)]
    intro t _ tu
    exact if_neg fun f => tu (penultimate_unique hm (by exact_mod_cast f) hu)
  rw [if_neg h,mul_zero]
  refine sum_eq_zero fun t _ => if_neg fun f => ?_
  have ht : (first P x t I d).card+1 = I.card := by exact_mod_cast f
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (first P x t I d).card by omega)
  exact h (mem_filter.mpr ⟨mem_compl.mpr (first_outside sub inside hi),t,ht⟩)

theorem correction_color (fail : Fails P x y η true A I Z W)
    (hm : 11 ≤ I.card) (b : ℝ) (d : Fin D) :
    (∑ t, (credit I.card (first P x t I d).card b (d ∈ P.forcedSet true A Z W)
      - linkWeight I.card (first P x t I d).card)) =
      b*(Loss.pairMean (Loss.linked (restrictedRecord P x A I d)) -
        (if d ∈ P.forcedSet true A Z W then 1 else 0)) -
      2/(I.card:ℝ)*(if d ∈ penultimate P x A I then 1 else 0) := by
  let L := fun t => linkWeight I.card (first P x t I d).card
  have eq (t : V) : credit I.card (first P x t I d).card b (d ∈ P.forcedSet true A Z W)
      - linkWeight I.card (first P x t I d).card =
      (if d ∈ P.forcedSet true A Z W then 0 else b*L t) -
        (if ((first P x t I d).card:ℝ)+1 = I.card then 2/(I.card:ℝ) else 0) := by
    unfold credit L
    ring
  simp_rw [eq]
  rw [sum_sub_distrib,penultimate_sum fail.subset fail.inside hm]
  by_cases h : d ∈ P.forcedSet true A Z W
  · simp only [if_pos h,sum_const_zero,forced_linked_fixed fail hm h,sub_self,mul_zero]
  simp only [if_neg h,sub_zero,← mul_sum,L,first_linked fail.subset fail.inside hm]

theorem correction_sum (fail : Fails P x y η true A I Z W)
    (hm : 11 ≤ I.card) (b : ℝ) :
    (∑ d, ∑ t, (credit I.card (first P x t I d).card b (d ∈ P.forcedSet true A Z W)
      - linkWeight I.card (first P x t I d).card)) =
      b*(Loss.C (restrictedRecord P x A I) - (P.forcedSet true A Z W).card) -
      2/(I.card:ℝ)*(penultimate P x A I).card := by
  simp_rw [correction_color fail hm]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,
    sum_boole,filter_mem_eq_inter,univ_inter,sum_boole,filter_mem_eq_inter,
    univ_inter,Loss.C_sum]

end
end V6.FailWalk
