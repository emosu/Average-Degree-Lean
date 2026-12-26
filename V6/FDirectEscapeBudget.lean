import V6.EscapeCosts

/-! Split the weight of the terminal set between failed preparations and
free choices hitting forbidden labels. Early failures are charged even
if the final free entry would be forbidden. -/
namespace V6.DCount.Direct
open Finset Escape
open scoped Classical
noncomputable section
variable {V A : Type} {U L : Finset V} {M : Finset A} {B : V → Finset A}

theorem budget (B : V → Finset A) (F : A → Finset V) (hm : 0 < M.card)
    (cover : ∀ i ∈ M, ∀ t ∈ U, t ∈ L ∨ i ∉ B t → t ∈ F i) :
    (U.card:ℝ) ≤ (∑ i ∈ M, ((F i).card:ℝ)) / M.card + bill (U \ L) M B := by
  let E := fun i => (U \ L).filter fun t => i ∈ B t
  have cap (i) (hi : i ∈ M) : (U.card:ℝ) ≤ ((F i).card:ℝ) + (E i).card := by
    have sub : U ⊆ F i ∪ E i := by
      intro t ht
      by_cases h : t ∈ L ∨ i ∉ B t
      · exact mem_union_left _ (cover i hi t ht h)
      rw [not_or,not_not] at h
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,h.1⟩,h.2⟩)
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have eq : (∑ i ∈ M, ((E i).card:ℝ)) =
      ∑ t ∈ U \ L, ((M ∩ B t).card:ℝ) := by
    calc
      _ = ∑ i ∈ M, ∑ t ∈ U \ L, if i ∈ B t then (1:ℝ) else 0 := by
        simp only [E,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        have q : M.filter (fun i => i ∈ B t) = M ∩ B t := by ext; simp
        rw [q]
  have st := sum_le_sum cap
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,eq,mul_comm] at st
  rw [bill,← sum_div,← add_div]
  exact (le_div_iff₀ (by exact_mod_cast hm : (0:ℝ) < M.card)).mpr st

theorem first_budget (U : Finset V) (B : V → Finset A) (hm : 0 < M.card) :
    (U.card:ℝ) ≤ (∑ i ∈ M, ((legal U B i).card:ℝ)) / M.card + bill U M B := by
  have h := budget (U:=U) (L:=∅) B (legal U B) hm (fun i _ t ht h =>
    mem_filter.mpr ⟨ht,h.resolve_left (by simp)⟩)
  simpa using h

end
end V6.DCount.Direct
