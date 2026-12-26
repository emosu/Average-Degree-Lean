import V6.Loss
import V6.LossGraph

/-!
Lemma 2.2 in the prescribed coloring space. Only the inverse-image bound is
provided by the caller. All sweep, permutation and endpoint rules are proved
using the edge-coloring definitions.
-/
namespace V6.Color
open Loss
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {Δ : ℕ} {P : Color V Δ} {x y : V} {R : Type*}

abbrev Outside (P : Color V Δ) (x : V) := {ξ : Fin Δ // ¬ P.miss x ξ}
abbrev Inside (P : Color V Δ) (x : V) := {i : Fin Δ // P.miss x i}

variable (h : Blank P x y) (I : Finset (Fin Δ)) (hin : ∀ i ∈ I, P.miss x i)

def trial (ξ : Outside P x) : Sweep (Space P x y) I V :=
  experiment h I Subtype.val (fun i => hin _ i.property) ξ.property

private theorem capacity_nonneg (hI : 2 ≤ I.card) (ξ : Outside P x)
    {r : Tests (Space P x y) I V R} {H : Space P x y → ℝ}
    (cap : Capacity (trial h I hin ξ) r H) : ∀ Q, 0 ≤ H Q := by
  have hn : 1 < Fintype.card I := by rw [Fintype.card_coe]; exact hI
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hn
  exact fun Q => le_trans (Nat.cast_nonneg _) (cap Q i j hij x).1

/-- One outside color, averaged over all proper colorings of the deleted
graph with the specified A, B and all ordered unequal labels from I. -/
theorem lemma_2_2 (hI : 2 ≤ I.card) (ξ : Outside P x)
    (r : Tests (Space P x y) I V R) (H : Space P x y → ℝ)
    (cap : Capacity (trial h I hin ξ) r H) :
    mean (fun Q => pairMean (losses (trial h I hin ξ) r Q)) ≤
      mean (fun Q => H Q * (1 - ∑ t, d I * freq (fun i : I => Q.val.record x i ξ) t *
        (d I * freq (fun i : I => Q.val.record x i ξ) t - 1) / norm I)) :=
  two_sweeps (trial h I hin ξ) r H (by rw [Fintype.card_coe]; exact hI)
    (capacity_nonneg h I hin hI ξ cap) cap

/-- All outside colors with the same multiplicity function. -/
theorem lemma_2_2_sum (hI : 2 ≤ I.card)
    (r : Outside P x → Tests (Space P x y) I V R) (H : Space P x y → ℝ)
    (cap : ∀ ξ, Capacity (trial h I hin ξ) (r ξ) H) :
    (∑ ξ, mean (fun Q => pairMean (losses (trial h I hin ξ) (r ξ) Q))) ≤
      mean (fun Q => H Q * (((Δ - Fintype.card (Inside P x) : ℕ) : ℝ) -
        C (fun (ξ : Outside P x) (i : I) => Q.val.record x i ξ))) := by
  have hcount : Fintype.card (Outside P x) = Δ - Fintype.card (Inside P x) := by
    rw [Fintype.card_subtype_compl (P.miss x), Fintype.card_fin]
  rw [← hcount]
  by_cases he : Nonempty (Outside P x)
  · obtain ⟨ξ⟩ := he
    exact sum_two_sweeps H (trial h I hin) r (by rw [Fintype.card_coe]; exact hI)
      (capacity_nonneg h I hin hI ξ (cap ξ)) cap
  · haveI : IsEmpty (Outside P x) := not_nonempty_iff.mp he
    simp [mean, C_sum]

end
end V6.Color
