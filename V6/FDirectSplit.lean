import V6.FDirectRatios

/-! Improved charges for a fixed ordered pair with an outside absence
label. The first-sweep cost is paid only for the actual tests. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x y z t : V}
    {a e g d i j c : Fin D} {A O F : Finset (Fin D)}

theorem first_mixed (sub : A ⊆ P.missing x) (hA : n ≤ A.card) (hn : 11 ≤ n)
    (hg : g ∈ A) (hd : d ∉ P.missing x) (U : Finset V) :
    (∑ i ∈ A.erase g, ((U ∩ Direct.bad P x g d i {g,i}).card:ℝ)) / ((A.card:ℝ)-1) ≤
      ∑ t ∈ U, Saving.loss n (N P x d t) := by
  have size : n-1 ≤ (A.erase g).card := by rw [card_erase_of_mem hg]; omega
  have h := first_sum U ((erase_subset g A).trans sub) size hn d
  rw [card_erase_of_mem hg,Nat.cast_sub (by omega : 1 ≤ A.card),Nat.cast_one] at h
  have p : (1:ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card by omega)
  refine le_trans (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr p)) h
  apply sum_le_sum
  intro i hi
  exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.rfl)
    (Direct.inside_outside (sub (mem_erase.mp hi).2) hd (mem_erase.mp hi).1 (sub hg))))

theorem first_outer (sub : A ⊆ P.missing x) (hA : n ≤ A.card) (hn : 11 ≤ n)
    (hg : g ∉ P.missing x) (hd : d ∉ P.missing x) (U : Finset V) :
    (∑ i ∈ A, ∑ j ∈ A.erase i, ((U ∩ Direct.bad P x g d i {i,j}).card:ℝ)) /
      ((A.card:ℝ)*(A.card-1)) ≤
      (∑ t ∈ U, Saving.loss n (N P x d t)) +
        Saving.omega (P.missing x).card n * double P x g d := by
  let B i := ((U ∩ Direct.hit P x d i).card:ℝ)
  let C i j := ((Late.lost (P.sweep x i d) x g i j).card:ℝ)
  have cap (i) (hi : i ∈ A) (j) (hj : j ∈ A.erase i) :
      ((U ∩ Direct.bad P x g d i {i,j}).card:ℝ) ≤ B i + C i j := by
    have q := late_outer (sub hi) (sub (mem_erase.mp hj).2) hg hd (mem_erase.mp hj).1
    have s : U ∩ Direct.bad P x g d i {i,j} ⊆
        (U ∩ Direct.hit P x d i) ∪ Late.lost (P.sweep x i d) x g i j := by
      intro t ht
      obtain ⟨hu,hb⟩ := mem_inter.mp ht
      exact mem_union.mpr ((mem_union.mp (q hb)).imp_left (fun p => mem_inter.mpr ⟨hu,p⟩))
    unfold B C
    exact_mod_cast (card_le_card s).trans (card_union_le _ _)
  have step := sum_le_sum (s:=A) (fun i hi => sum_le_sum (cap i hi))
  simp only [sum_add_distrib] at step
  have eq : (∑ i ∈ A, ∑ _j ∈ A.erase i, B i) = (∑ i ∈ A, B i)*((A.card:ℝ)-1) := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub (by omega : 1 ≤ A.card),
      Nat.cast_one,mul_comm]
  rw [eq] at step
  have p : (2:ℝ) ≤ A.card := by exact_mod_cast (show 2 ≤ A.card by omega)
  have pos : 0 < (A.card:ℝ)-1 := by linarith
  have sc := div_le_div_of_nonneg_right step
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.card) pos.le)
  rw [add_div,mul_div_mul_right _ _ pos.ne'] at sc
  exact sc.trans (add_le_add (first_sum U sub (by omega) hn d) (double_ratio sub hA hn g d))

end
end V6.DCount.Dispatch
