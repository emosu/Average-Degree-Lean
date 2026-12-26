import V6.PairChoiceEdges

/-! The fixed-range selection in Claim 8.1. At each end we may choose
which of two labels supplies the single entry and which supplies the pair. -/

namespace V6.Select
open Finset

variable {α : Type} [DecidableEq α] {N : Finset α}

/-- A failed choice of distinct representatives leaves a common five-set,
and both chosen pairs lie inside it. -/
private theorem same_list {S T U : Finset α}
    (hs : 5 ≤ S.card) (ht : 5 ≤ T.card) (hu : U.card ≤ 4)
    (no : ∀ p ∈ S, ∀ q ∈ T, p ≠ q → p ∉ U → q ∉ U → False) :
    S = T ∧ S.card = 5 ∧ U ⊆ S := by
  have ns : ¬ S ⊆ U := fun h => by have := card_le_card h; omega
  have nt : ¬ T ⊆ U := fun h => by have := card_le_card h; omega
  obtain ⟨p,sp,up⟩ := not_subset.mp ns
  obtain ⟨q,tq,uq⟩ := not_subset.mp nt
  obtain rfl : p = q := by
    by_contra ne
    exact no p sp q tq ne up uq
  have su : S ⊆ insert p U := by
    intro b hb
    by_cases bu : b ∈ U
    · exact mem_insert_of_mem bu
    exact mem_insert.mpr (.inl (by
      by_contra ne
      exact no b hb p tq ne bu up))
  have tu : T ⊆ insert p U := by
    intro b hb
    by_cases bu : b ∈ U
    · exact mem_insert_of_mem bu
    exact mem_insert.mpr (.inl (by
      by_contra ne
      exact no p sp b hb (Ne.symm ne) up bu))
  have cap : (insert p U).card ≤ 5 := (card_insert_le _ _).trans (Nat.succ_le_succ hu)
  have t := eq_of_subset_of_card_le tu (cap.trans ht)
  have s := eq_of_subset_of_card_le su (cap.trans hs)
  exact ⟨s.trans t.symm,le_antisymm ((card_le_card su).trans cap) hs,
    by rw [s]; exact subset_insert _ _⟩

/-- Select two disjoint pairs and two distinct single entries, each outside
the selected pairs. The index of the single entry is the complementary
Boolean index at that end. -/
theorem choose_pairs {D₁ D₂ : Bool → Finset α} {E₁ E₂ : Bool → Finset (Finset α)}
    (hn : 9 ≤ N.card) (h₁ : ∀ i, Flex N (D₁ i) (E₁ i))
    (h₂ : ∀ i, Flex N (D₂ i) (E₂ i)) :
    ∃ (i j : Bool) (e f : Finset α) (p q : α),
      e ∈ E₁ i ∧ f ∈ E₂ j ∧ Disjoint e f ∧ p ∈ D₁ (!i) ∧ q ∈ D₂ (!j) ∧
      p ≠ q ∧ p ∉ e ∪ f ∧ q ∉ e ∪ f := by
  by_contra no
  have must (i j : Bool) (e f : Finset α) (he : e ∈ E₁ i) (hf : f ∈ E₂ j)
      (dis : Disjoint e f) :
      D₁ (!i) = D₂ (!j) ∧ (D₁ (!i)).card = 5 ∧ e ∪ f ⊆ D₁ (!i) := by
    have sz : (e ∪ f).card ≤ 4 := by
      rw [card_union_of_disjoint dis, ((h₁ i).edges e he).2, ((h₂ j).edges f hf).2]
    apply same_list (h₁ (!i)).five (h₂ (!j)).five sz
    exact fun p hp q hq ne np nq => no ⟨i,j,e,f,p,q,he,hf,dis,hp,hq,ne,np,nq⟩
  have eq (i : Bool) : D₁ (!i) = D₂ true ∧ (D₁ (!i)).card = 5 := by
    obtain ⟨e,he,f,hf,dis⟩ := two_pairs hn (h₁ i) (h₂ false)
    exact ⟨(must i false e f he hf dis).1,(must i false e f he hf dis).2.1⟩
  have swap : D₁ false = D₁ true := (eq true).1.trans (eq false).1.symm
  have special : ∃ e ∈ E₁ false, ¬ e ⊆ D₁ true := by
    rw [← swap]
    exact (h₁ false).extra (eq true).2
  obtain ⟨e,he,f,hf,dis,out⟩ := outside_pairs hn (h₁ false) (h₂ false)
    (show (D₁ true).card ≤ 5 from (eq false).2.le) special
  exact out (must false false e f he hf dis).2.2

end V6.Select
