import V6.FailSelectTests

/-! Coverage of all eligible small terminals, with and without an
opening. The estimate uses exactly the same test set as select_large. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}

open Real
variable [Fintype V] {S : Finset V} {k : ℕ}

theorem Base.select_small (s : Base P x y z w a e β fixed R W l)
    (hd : 2 ≤ D) (sub : X ⊆ S)
    (hk : (excluded P x a e fixed W).card ≤ k) (γ : V → Fin D)
    (terms : ∀ t ∈ X, Terminal P x y z w t (excluded P x a e fixed W) (γ t))
    (L : V → ℝ) (small : ∀ t ∈ X, L t ≤ (log D)^2)
    (cap : ∀ t ∈ X, L t ≤ (((P.missing t).card - 1 : ℕ):ℝ)) :
    (∑ t ∈ X, L t) ≤ (∑ t ∈ X, ((tests P x y z w t a e β fixed R W (γ t)).card:ℝ))
      + smallPrice D k (P.maxMiss S hd) := by
  by_cases yes : ∃ B I O, opening P B x y z w a e R W I O
  · obtain ⟨B,I,O,op⟩ := yes
    obtain ⟨J,_,op',pd,_⟩ := s.pad (Q:=∅) op (by simp) (by simp)
    refine (s.small_weight op' hd sub hk γ terms L small cap).trans
      (add_le_add (sum_le_sum fun t ht => Nat.cast_le.mpr (card_le_card ?_)) le_rfl)
    unfold smallTests
    split
    · exact empty_subset _
    · next hn => exact charge_subset op' pd (ordinary ht (terms t ht) hn).1
  let H := insert β (excluded P x a e fixed W ∪ (∅ : Finset (Fin D)))
  have pt (t) (ht : t ∈ X) :
      L t ≤ ((tests P x y z w t a e β fixed R W (γ t)).card:ℝ) +
        (P.missing t ∩ H).card := by
    apply le_trans (cap t ht)
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    apply le_trans (Nat.sub_le _ _)
    rw [late_cover P x t a e β fixed W ∅]
    exact Nat.add_le_add_right (card_le_card
      (late_subset (s.closed yes) (by simp) (by simp) s (terms t ht) (by simp))) _
  have h := sum_le_sum pt
  rw [sum_add_distrib] at h
  have hc : (H.card:ℝ) ≤ (k:ℝ)+6 := by
    have q : H.card ≤ k+6 := by
      unfold H
      rw [union_empty]
      exact (card_insert_le _ _).trans (by omega)
    exact_mod_cast q
  have nn := Joint.Plan.max_nn P S hd
  have price := (Joint.Eta.count P X S sub H hd).trans (mul_le_mul_of_nonneg_right hc nn)
  exact h.trans (add_le_add le_rfl (price.trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sq_nonneg _)))))

end
end V6.FailSelect
