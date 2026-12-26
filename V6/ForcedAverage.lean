import V6.ForcedPairs

/-!
Normalized versions of the linked-color estimates for Lemma 6.2. The finite
error term tends to zero whenever the size of A tends to infinity.
-/
namespace V6.Color
open Finset Loss
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D}
    {x y : V} {η : Fin D} {A : Finset (Fin D)}

/-- The mean linked-color count divided by the size of the palette. -/
def linkedRate (P : Color V D) (x y : V) (A : Finset (Fin D)) : ℝ :=
  mean (fun Q : Space P x y => C (Q.val.pathRecord x A)) / D

/-- Unbounded range, with the error 2/|A| instead of unspecified o(1). -/
theorem forced_rate_unbounded (ha : 2 ≤ A.card)
    (Z : Space P x y → Finset V) (W : Space P x y → V → Finset (Fin D))
    (h : ∀ Q, Fails Q.val x y η false A A (Z Q) (W Q)) :
    mean (fun Q : Space P x y =>
      ((Q.val.forcedSet false A (Z Q) (W Q)).card : ℝ)) / D ≤
        P.linkedRate x y A + 2 / A.card := by
  let L := fun Q : Space P x y => C (Q.val.pathRecord x A)
  let F := fun Q : Space P x y =>
    ((Q.val.forcedSet false A (Z Q) (W Q)).card : ℝ)
  have hp : (0:ℝ) < D := by exact_mod_cast (Nat.zero_le _).trans_lt η.isLt
  have hb := mean_linear_bound F L (fun _ => 0) 0 (2*D / A.card) (fun Q => by
    simpa only [zero_mul,add_zero] using (h Q).linked_unbounded ha)
  change mean F / D ≤ mean L / D + 2 / A.card
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  simpa only [zero_mul,add_zero,div_mul_eq_mul_div] using hb

/-- Fixed range. The averaging over the unreserved subset is inside the
average over the coloring space. -/
theorem forced_rate_fixed (ha : 5 ≤ A.card)
    (Z : Space P x y → Finset A → Finset V)
    (W : Space P x y → Finset A → V → Finset (Fin D))
    (h : ∀ Q, ∀ S ∈ powersetCard (A.card-3) (univ : Finset A),
        Fails Q.val x y η true A (labels S) (Z Q S) (W Q S)) :
    mean (fun Q : Space P x y =>
      (∑ S ∈ powersetCard (A.card-3) (univ : Finset A),
        ((Q.val.forcedSet true A (Z Q S) (W Q S)).card : ℝ)) /
        (powersetCard (A.card-3) (univ : Finset A)).card) / D ≤
      P.linkedRate x y A := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun Q _ => linked_fixed ha (Z Q) (W Q) (h Q)

end
end V6.Color
