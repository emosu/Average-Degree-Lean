import V6.DMixInject

/-! Combined mixed-pair contribution through destinations in Section 5.
Average over the same coloring space in the two orders. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D}
    {x y v t : V} {i m c : Fin D} {j : ℕ}

private theorem mixed_fee (P : Color V D) (x : V) (c : Fin D) (j : ℕ) :
    (∑ i ∈ P.missing x, ((primary P x c j i).card +
      (residual P x c i + (secondary P x c j i).card))) ≤
      EP.mixed (P.missing x).card j (N P x c) := by
  rw [sum_add_distrib,sum_add_distrib,sum_secondary,sum_residual,EP.mixed]
  have h := sum_primary P x c j
  omega

private theorem swap_average (h : P.Blank x y) (i : Fin D) (hi : i ∈ P.missing x)
    (c : Fin D) (j : ℕ) :
    (∑ Q : Space P x y, (secondary (Q.val.sweep x i c) x c j i).card) =
    ∑ Q : Space P x y, (secondary Q.val x c j i).card :=
  Equiv.sum_comp (perm h (mem_missing.mp hi) c) (fun Q => (secondary Q.val x c j i).card)

theorem mixed_bound (h : P.Blank x y) (hc : c ∉ P.missing x) (j : ℕ) :
    ∑ Q : Space P x y, ∑ i ∈ P.missing x,
      ((mixed Q.val x y j i c).card + (mixed Q.val x y j c i).card) ≤
    ∑ Q : Space P x y, EP.mixed (P.missing x).card j (N Q.val x c) := by
  have miss (Q : Space P x y) : Q.val.missing x = P.missing x := by
    ext i; simp only [mem_missing,Q.property.2.1]
  calc
    _ ≤ ∑ Q : Space P x y, ∑ i ∈ P.missing x,
         ((primary Q.val x c j i).card +
           (residual Q.val x c i + (secondary (Q.val.sweep x i c) x c j i).card)) := by
      apply sum_le_sum
      intro Q _
      apply sum_le_sum
      intro i hi
      have b := h.transfer Q.property.1
      have ix : i ∈ Q.val.missing x := (miss Q).symm ▸ hi
      have cx : c ∉ Q.val.missing x := (miss Q).symm ▸ hc
      exact Nat.add_le_add (primary_bound b ix cx j) (secondary_bound b ix cx j)
    _ = ∑ Q : Space P x y, ∑ i ∈ P.missing x,
         ((primary Q.val x c j i).card +
           (residual Q.val x c i + (secondary Q.val x c j i).card)) := by
      simp only [sum_add_distrib]
      congr 2
      rw [sum_comm,sum_comm (f := fun Q : Space P x y => fun i => (secondary Q.val x c j i).card)]
      exact sum_congr rfl fun i hi => swap_average h _ hi c j
    _ ≤ _ := by
      apply sum_le_sum
      intro Q _
      rw [← miss Q]
      exact mixed_fee _ _ _ _

end
end V6.DCount
