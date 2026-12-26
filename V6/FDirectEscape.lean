import V6.FDirectEscapeLegal
import V6.FDirectEscapeBudget

/-! Averaged bounds for the actual blocked tests. Only failed terminals in
the blocked list are charged, leaving the remainder available to other
lists. -/
namespace V6.DCount.Direct
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x w t : V}
    {g d i j c : Fin D} {A O S : Finset (Fin D)} {U : Finset V} {B : V → Finset (Fin D)}

theorem BlockedList.inside_cost (h : BlockedList P x A g d U B)
    (sub : A ⊆ P.missing x) (hg : g ∈ A) (hd : d ∉ P.missing x)
    (hA : n ≤ A.card) (hn : 11 ≤ n) :
    (U.card:ℝ) ≤ (∑ i ∈ A.erase g, ((U ∩ bad P x g d i {g,i}).card:ℝ)) / ((A.card:ℝ)-1)
      + 6 * T1 n / ((n:ℝ)-1) := by
  have size : n-1 ≤ (A.erase g).card := by rw [card_erase_of_mem hg]; omega
  have bill1 := last_cost B h.small size hn (h.inside_final sub hg hd)
  have hh := budget (U:=U) (L:=∅) (M:=A.erase g) B
    (fun i => U ∩ bad P x g d i {g,i}) (by omega)
    (fun _ hi _ ht ht' => mem_inter.mpr ⟨ht,h.inside_reject hg hi ht
      (ht'.resolve_left (by simp))⟩)
  rw [sdiff_empty,card_erase_of_mem hg,Nat.cast_sub (by omega : 1 ≤ A.card),Nat.cast_one] at hh
  exact hh.trans (add_le_add le_rfl bill1)

theorem BlockedList.middle_cost (h : BlockedList P x A g d U B)
    (sub : A ⊆ P.missing x) (hg : g ∉ P.missing x) (hd : d ∈ A)
    (hA : n ≤ A.card) (hn : 11 ≤ n) :
    (U.card:ℝ) ≤ (∑ j ∈ A.erase d, ((U ∩ bad P x g d d {d,j}).card:ℝ)) / ((A.card:ℝ)-1)
      + 6 * T1 n / ((n:ℝ)-1) := by
  have size : n-1 ≤ (A.erase d).card := by rw [card_erase_of_mem hd]; omega
  have bill1 := last_cost (U:=U \ lost P x g d) B (fun t ht => h.small t (mem_sdiff.mp ht).1)
    size hn (h.middle_final sub hg hd)
  have hh := budget (U:=U) (L:=lost P x g d) (M:=A.erase d) B
    (fun j => U ∩ bad P x g d d {d,j}) (by omega)
    (fun j hj _ ht ht' => mem_inter.mpr ⟨ht,ht'.elim
      (fun early => h.lost_early ht hg (sub hd) early j)
      (h.middle_reject hd hj ht)⟩)
  rw [card_erase_of_mem hd,Nat.cast_sub (by omega : 1 ≤ A.card),Nat.cast_one] at hh
  exact hh.trans (add_le_add le_rfl bill1)

theorem BlockedList.outer_cost (h : BlockedList P x A g d U B)
    (sub : A ⊆ P.missing x) (hg : g ∉ P.missing x) (hd : d ∉ P.missing x)
    (hA : n ≤ A.card) (hn : 11 ≤ n) :
    (U.card:ℝ) ≤ (∑ i ∈ A, ∑ j ∈ A.erase i, ((U ∩ bad P x g d i {i,j}).card:ℝ)) /
      ((A.card:ℝ)*(A.card-1)) + F2 n := by
  let F := fun i j => U ∩ bad P x g d i {i,j}
  let erase' := fun i => @Finset.erase (Fin D)
    (fun a b => Classical.propDecidable (a = b)) A i
  have erase_eq (i) : erase' i = A.erase i :=
    congrArg (fun dec => @Finset.erase (Fin D) dec A i) (Subsingleton.elim _ _)
  have late : ∀ i ∈ A, ∀ j ∈ erase' i,
      (legal (legal U B i \ early P x g d i) B j).card ≤ 1 := by
    simp only [erase_eq]
    exact h.outer_final sub hg hd
  have bill2 : bill U A B +
      (∑ i ∈ A, bill (legal U B i \ early P x g d i) (erase' i) B) / A.card ≤ F2 n :=
    Escape.outside_cost B (early P x g d) h.small hA hn
      (fun _ hi => early_le (sub hi) hg d) late
  simp only [erase_eq] at bill2
  have inner (i) (hi : i ∈ A) :
      ((legal U B i).card:ℝ) ≤ (∑ j ∈ A.erase i, ((F i j).card:ℝ)) / ((A.card:ℝ)-1) +
        bill (legal U B i \ early P x g d i) (A.erase i) B := by
    have hh := budget (U:=legal U B i) (L:=early P x g d i) (M:=A.erase i) B (F i)
      (by rw [card_erase_of_mem hi]; omega)
      (fun j hj _ ht ht' => mem_inter.mpr ⟨(legal_iff.mp ht).1,ht'.elim
        (fun early => h.outside_early (legal_iff.mp ht).1 hg hd early j)
        (h.outer_reject hi hj ht)⟩)
    rwa [card_erase_of_mem hi,Nat.cast_sub (by omega : 1 ≤ A.card),Nat.cast_one] at hh
  have st := sum_le_sum inner
  rw [sum_add_distrib,← sum_div] at st
  have v := div_le_div_of_nonneg_right st (Nat.cast_nonneg (α:=ℝ) A.card)
  have eq (a b c : ℝ) : a/b/c = a/(c*b) := by
    simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]
  rw [add_div,eq] at v
  have first := first_budget (M:=A) U B (by omega)
  unfold F at v
  linarith only [v,first,bill2]

end
end V6.DCount.Direct
