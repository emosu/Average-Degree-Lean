import V6.FDirect

/-! Conditioning the mixed row on the avoidance of two more colors.
The two forbidden colors may vary with the terminal. -/
namespace V6.DCount.Dispatch
open Finset
open scoped Classical
noncomputable section
variable {V L : Type} {U : Finset V} {M : Finset L} {b : ℕ}

theorem draw_count (B Z : L → Finset V)
    (cover : ∀ t ∈ U, ∃ Q : Finset L, Q.card ≤ b ∧
      ∀ i ∈ M, i ∉ Q → t ∈ B i ∨ t ∈ Z i) :
    U.card * (M.card - b) ≤
      (∑ i ∈ M, (U ∩ B i).card) + (∑ i ∈ M, (Z i).card) := by
  calc
    _ = ∑ _t ∈ U, (M.card - b) := by simp
    _ ≤ ∑ t ∈ U, ∑ i ∈ M, if t ∈ B i ∨ t ∈ Z i then 1 else (0 : ℕ) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨Q,q,ok⟩ := cover t ht
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      refine ((Nat.sub_le_sub_left q _).trans (le_card_sdiff Q M)).trans
        (card_le_card fun i hi => ?_)
      obtain ⟨im,ni⟩ := mem_sdiff.mp hi
      exact mem_filter.mpr ⟨im,ok i im ni⟩
    _ ≤ _ := by
      rw [sum_comm,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      refine (card_le_card ?_).trans (card_union_le (U ∩ B i) (Z i))
      intro t ht
      obtain ⟨tu,h⟩ := mem_filter.mp ht
      exact mem_union.mpr (h.imp_left fun tb => mem_inter.mpr ⟨tu,tb⟩)

theorem conditioned (B Z : L → Finset V) (size : b < M.card)
    (cover : ∀ t ∈ U, ∃ Q : Finset L, Q.card ≤ b ∧
      ∀ i ∈ M, i ∉ Q → t ∈ B i ∨ t ∈ Z i) :
    (U.card : ℝ) ≤ (∑ i ∈ M, ((U ∩ B i).card : ℝ)) / ((M.card : ℝ) - b) +
      (∑ i ∈ M, ((Z i).card : ℝ)) / ((M.card : ℝ) - b) := by
  have pos : (0:ℝ) < (M.card : ℝ) - b := sub_pos.mpr (Nat.cast_lt.mpr size)
  rw [← add_div,le_div_iff₀ pos]
  have k := Nat.cast_le (α := ℝ) |>.mpr (draw_count B Z cover)
  simpa only [Nat.cast_mul,Nat.cast_sub size.le,Nat.cast_add,Nat.cast_sum] using k

theorem extra_charge {u f z m : ℝ} (hm : 2 < m) (hf : f ≤ m)
    (cover : u ≤ f / (m-2) + z / (m-2)) :
    u ≤ f / m + 2 / (m-2) + z / (m-2) := by
  have pm : 0 < m := by linarith
  have pq : 0 < m-2 := by linarith
  refine cover.trans (add_le_add_right ?_ _)
  rw [← sub_le_iff_le_add, ← sub_div, div_le_div_iff₀ pq pm]
  linarith

theorem mixed_conditioned (B Z : L → Finset V) (size : 2 < M.card)
    (cap : ∀ i ∈ M, (B i).card ≤ 1)
    (cover : ∀ t ∈ U, ∃ Q : Finset L, Q.card ≤ 2 ∧
      ∀ i ∈ M, i ∉ Q → t ∈ B i ∨ t ∈ Z i) :
    (U.card : ℝ) ≤ (∑ i ∈ M, ((U ∩ B i).card : ℝ)) / (M.card : ℝ) +
      2 / ((M.card : ℝ) - 2) + (∑ i ∈ M, ((Z i).card : ℝ)) / ((M.card : ℝ) - 2) := by
  refine extra_charge (by exact_mod_cast size) ?_ ?_
  · have h : ∀ i ∈ M, ((U ∩ B i).card : ℝ) ≤ 1 := fun i hi => by
      exact_mod_cast (card_le_card inter_subset_right).trans (cap i hi)
    simpa using sum_le_sum h
  · simpa using conditioned B Z size cover

end
end V6.DCount.Dispatch