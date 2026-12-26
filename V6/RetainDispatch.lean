import V6.RetainDispatchCombine
import V6.RetainDispatchWeight
import V6.FDirectEscape

/-! Section 5. Fixed-label estimates for all four table rows. The loss
after preparation is indexed everywhere by the output colors l,m, in
that order. Its two successive sweeps use m first, then l. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x y z : V}
  {F : Finset (Fin D)} {a e g d : Fin D}

theorem targets_ii (hg : g ∈ (choices P x F a e)) (hd : d ∈ (choices P x F a e)) :
    ((targets P x y z F a e g d).card:ℝ) ≤ ((lateSet P x z e g d g d).card:ℝ) := by
  obtain ⟨_,b⟩ := residual_blocked P x y z F a e g d
  have h := split_card P x y z F a e g d
  rw [b.both_inside sdiff_subset hg hd,card_empty,Nat.cast_zero,zero_add] at h
  rw [← h]
  exact Nat.cast_le.mpr (card_le_card (both_inside hg hd))

theorem targets_io (hg : g ∈ (choices P x F a e)) (hd : d ∉ P.missing x)
    (hA : n ≤ (choices P x F a e).card) (hn : 11 ≤ n) :
    ((targets P x y z F a e g d).card:ℝ) ≤
      (∑ i ∈ (choices P x F a e).erase g, ((Direct.bad P x g d i {g,i}).card:ℝ)) / (((choices P x F a e).card:ℝ)-1) +
      (6 * Escape.T1 n / ((n:ℝ)-1) + 2 / ((n:ℝ)-3)) +
      (∑ i ∈ (choices P x F a e).erase g, ((lateSet P x z e g d g i).card:ℝ)) / (((choices P x F a e).card:ℝ)-3) := by
  let A := choices P x F a e
  let B (i : Fin D) := Direct.bad P x g d i {g,i}
  let Z (i : Fin D) := lateSet P x z e g d g i
  have na : (n:ℝ) ≤ A.card := by exact_mod_cast hA
  have n11 : (11:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨_,b⟩ := residual_blocked P x y z F a e g d
  refine two_lists (split_card P x y z F a e g d) (by change 0 ≤ (A.card:ℝ)-1; linarith)
    (bad_total P x y z F a e g d (A.erase g) B)
    (b.inside_cost sdiff_subset hg hd hA hn) ?_
  have size : 2 < (A.erase g).card := by
    rw [card_erase_of_mem hg]
    omega
  have cap (i) (hi : i ∈ A.erase g) : (B i).card ≤ 1 := by
    obtain ⟨ig,ia⟩ := mem_erase.mp hi
    exact (card_le_card (Direct.inside_outside (mem_sdiff.mp ia).1 hd ig
      (mem_sdiff.mp hg).1)).trans (Direct.hit_one _ _ _ _)
  have h := mixed_conditioned (U := held P x y z F a e g d) B Z size cap
    (fun _ ht => inside_outside hg hd ht)
  have eq : ((A.erase g).card:ℝ) = (A.card:ℝ)-1 := by
    rw [card_erase_of_mem hg,Nat.cast_sub (card_pos.mpr ⟨g,hg⟩ : 1 ≤ A.card),Nat.cast_one]
  rw [eq,show (A.card:ℝ)-1-2 = (A.card:ℝ)-3 by ring] at h
  exact h.trans (add_le_add_right (add_le_add_left
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by linarith) (by linarith)) _) _)

theorem targets_oi (hg : g ∉ P.missing x) (hd : d ∈ (choices P x F a e))
    (hA : n ≤ (choices P x F a e).card) (hn : 11 ≤ n) :
    ((targets P x y z F a e g d).card:ℝ) ≤
      (∑ j ∈ (choices P x F a e).erase d, ((Direct.bad P x g d d {d,j}).card:ℝ)) / (((choices P x F a e).card:ℝ)-1) +
      6 * Escape.T1 n / ((n:ℝ)-1) +
      (∑ j ∈ (choices P x F a e).erase d, ((lateSet P x z e g d d j).card:ℝ)) / (((choices P x F a e).card:ℝ)-1) := by
  let A := choices P x F a e
  let B (j : Fin D) := Direct.bad P x g d d {d,j}
  let Z (j : Fin D) := lateSet P x z e g d d j
  have na : (n:ℝ) ≤ A.card := by exact_mod_cast hA
  have n11 : (11:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (A.card:ℝ)-1 := by linarith
  obtain ⟨_,b⟩ := residual_blocked P x y z F a e g d
  refine one_list (split_card P x y z F a e g d) pos.le
    (bad_total P x y z F a e g d (A.erase d) B)
    (b.middle_cost sdiff_subset hg hd hA hn) ?_
  rw [← add_div,le_div_iff₀ pos]
  exact bound_one hd B Z fun _ hm => outside_inside hg hd hm

theorem targets_oo (hg : g ∉ P.missing x) (hd : d ∉ P.missing x)
    (hA : n ≤ (choices P x F a e).card) (hn : 11 ≤ n) :
    ((targets P x y z F a e g d).card:ℝ) ≤
      (∑ i ∈ (choices P x F a e), ∑ j ∈ (choices P x F a e).erase i, ((Direct.bad P x g d i {i,j}).card:ℝ)) /
        (((choices P x F a e).card:ℝ)*((choices P x F a e).card-1)) + Escape.F2 n +
      (∑ i ∈ (choices P x F a e), ∑ j ∈ (choices P x F a e).erase i, ((lateSet P x z e g d i j).card:ℝ)) /
        (((choices P x F a e).card:ℝ)*((choices P x F a e).card-1)) := by
  let A := choices P x F a e
  let B (i j : Fin D) := Direct.bad P x g d i {i,j}
  let Z (i j : Fin D) := lateSet P x z e g d i j
  have na : (n:ℝ) ≤ A.card := by exact_mod_cast hA
  have n11 : (11:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (A.card:ℝ)*(A.card-1) := mul_pos (by linarith) (by linarith)
  obtain ⟨_,b⟩ := residual_blocked P x y z F a e g d
  refine one_list (split_card P x y z F a e g d) pos.le
    (bad_outer P x y z F a e g d A B)
    (b.outer_cost sdiff_subset hg hd hA hn) ?_
  rw [← add_div,le_div_iff₀ pos]
  exact bound_two B Z fun _ hi _ hj => both_outside hg hd hi hj

theorem targets_io' (hg : g ∈ (choices P x F a e)) (hd : d ∉ P.missing x)
    (hA : n ≤ (choices P x F a e).card) (hn : 11 ≤ n) :
    ((targets P x y z F a e g d).card:ℝ) ≤
      (∑ i ∈ (choices P x F a e).erase g, ((targets P x y z F a e g d ∩ Direct.bad P x g d i {g,i}).card:ℝ)) / (((choices P x F a e).card:ℝ)-1) +
      (6 * Escape.T1 n / ((n:ℝ)-1) + 2 / ((n:ℝ)-3)) +
      (∑ i ∈ (choices P x F a e).erase g, ((lateSet P x z e g d g i).card:ℝ)) / (((choices P x F a e).card:ℝ)-3) := by
  let A := choices P x F a e
  let B (i : Fin D) := Direct.bad P x g d i {g,i}
  let Z (i : Fin D) := lateSet P x z e g d g i
  have na : (n:ℝ) ≤ A.card := by exact_mod_cast hA
  have n11 : (11:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨_,b⟩ := residual_blocked P x y z F a e g d
  refine two_lists (split_card P x y z F a e g d) (by change 0 ≤ (A.card:ℝ)-1; linarith)
    (bad_total_inter P x y z F a e g d (A.erase g) B)
    (b.inside_cost sdiff_subset hg hd hA hn) ?_
  have size : 2 < (A.erase g).card := by
    rw [card_erase_of_mem hg]
    omega
  have cap (i) (hi : i ∈ A.erase g) : (B i).card ≤ 1 := by
    obtain ⟨ig,ia⟩ := mem_erase.mp hi
    exact (card_le_card (Direct.inside_outside (mem_sdiff.mp ia).1 hd ig
      (mem_sdiff.mp hg).1)).trans (Direct.hit_one _ _ _ _)
  have h := mixed_conditioned (U := held P x y z F a e g d) B Z size cap
    (fun _ ht => inside_outside hg hd ht)
  have eq : ((A.erase g).card:ℝ) = (A.card:ℝ)-1 := by
    rw [card_erase_of_mem hg,Nat.cast_sub (card_pos.mpr ⟨g,hg⟩ : 1 ≤ A.card),Nat.cast_one]
  rw [eq,show (A.card:ℝ)-1-2 = (A.card:ℝ)-3 by ring] at h
  exact h.trans (add_le_add_right (add_le_add_left
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by linarith) (by linarith)) _) _)

theorem targets_oo' (hg : g ∉ P.missing x) (hd : d ∉ P.missing x)
    (hA : n ≤ (choices P x F a e).card) (hn : 11 ≤ n) :
    ((targets P x y z F a e g d).card:ℝ) ≤
      (∑ i ∈ (choices P x F a e), ∑ j ∈ (choices P x F a e).erase i, ((targets P x y z F a e g d ∩ Direct.bad P x g d i {i,j}).card:ℝ)) /
        (((choices P x F a e).card:ℝ)*((choices P x F a e).card-1)) + Escape.F2 n +
      (∑ i ∈ (choices P x F a e), ∑ j ∈ (choices P x F a e).erase i, ((lateSet P x z e g d i j).card:ℝ)) /
        (((choices P x F a e).card:ℝ)*((choices P x F a e).card-1)) := by
  let A := choices P x F a e
  let B (i j : Fin D) := Direct.bad P x g d i {i,j}
  let Z (i j : Fin D) := lateSet P x z e g d i j
  have na : (n:ℝ) ≤ A.card := by exact_mod_cast hA
  have n11 : (11:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (A.card:ℝ)*(A.card-1) := mul_pos (by linarith) (by linarith)
  obtain ⟨_,b⟩ := residual_blocked P x y z F a e g d
  refine one_list (split_card P x y z F a e g d) pos.le
    (bad_outer_inter P x y z F a e g d A B)
    (b.outer_cost sdiff_subset hg hd hA hn) ?_
  rw [← add_div,le_div_iff₀ pos]
  exact bound_two B Z fun _ hi _ hj => both_outside hg hd hi hj

end
end V6.DCount.Dispatch