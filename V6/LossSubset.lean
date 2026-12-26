import V6.LossPairs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sets

/-!
The uniform-subset assertion immediately before Lemma 2.2. The identity
is pointwise in the coloring. A uniform m-subset and then a uniform
ordered distinct pair from that subset give a uniform ordered pair.
-/
namespace V6.Loss
open Finset
noncomputable section

variable {A X T : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

/-- Count all m-subsets containing a specified unequal pair by taking
complements in A and avoiding both labels. -/
theorem containing_pair (hm : m ≤ Fintype.card A) {i j : A} (hij : i ≠ j) :
    ((powersetCard m (univ : Finset A)).filter (fun s => {i, j} ⊆ s)).card =
      Nat.choose (Fintype.card A - 2) (Fintype.card A - m) := by
  let B : Finset A := {i,j}
  have hh : ((powersetCard m (univ : Finset A)).filter (fun s => B ⊆ s)).card =
      (powersetCard (Fintype.card A - m) Bᶜ).card := by
    refine card_bij' (fun s _ => sᶜ) (fun s _ => sᶜ) ?_ ?_
      (fun _ _ => compl_compl _) (fun _ _ => compl_compl _)
    · intro s hs
      obtain ⟨hs, hb⟩ := mem_filter.mp hs
      exact mem_powersetCard.mpr ⟨compl_subset_compl.mpr hb,
        by rw [card_compl, (mem_powersetCard.mp hs).2]⟩
    · intro s hs
      obtain ⟨hb, hc⟩ := mem_powersetCard.mp hs
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_compl, hc]; omega⟩, subset_compl_comm.mp hb⟩
  rw [hh, card_powersetCard, card_compl, show B.card = 2 from card_pair hij]

theorem pairSum_subtype (b : A → A → ℝ) (s : Finset A) :
    pairSum (fun i j : s => b i j) =
      ∑ i, ∑ j, if {i,j} ⊆ s then (if i = j then 0 else b i j) else 0 := by
  have hsum (f : A → ℝ) : (∑ i : s, f i) = ∑ i, if i ∈ s then f i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    exact (sum_subtype s (fun _ => Iff.rfl) f).symm
  unfold pairSum
  simp only [Subtype.ext_iff]
  rw [hsum (fun i => ∑ j : s, if i = j.val then 0 else b i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [hsum (fun j => if i = j then 0 else b i j)]
  by_cases hi : i ∈ s <;> simp [insert_subset_iff, singleton_subset_iff, hi]

theorem total_subsets (hm : m ≤ Fintype.card A) (b : A → A → ℝ) :
    (∑ s ∈ powersetCard m (univ : Finset A), pairSum (fun i j : s => b i j)) =
      (Nat.choose (Fintype.card A - 2) (Fintype.card A - m) : ℝ) * pairSum b := by
  simp_rw [pairSum_subtype b]
  rw [sum_comm, pairSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  rw [← sum_filter, sum_const, containing_pair hm hij, nsmul_eq_mul]

theorem total_subset_means (hm : m ≤ Fintype.card A) (b : A → A → ℝ) :
    (∑ s ∈ powersetCard m (univ : Finset A), pairMean (fun i j : s => b i j)) =
      (Nat.choose (Fintype.card A - 2) (Fintype.card A - m) : ℝ) * pairSum b /
        ((m : ℝ) * (m - 1 : ℝ)) := by
  rw [← total_subsets hm, sum_div]
  refine sum_congr rfl fun s hs => ?_
  rw [pairMean, norm, d, Fintype.card_coe, (mem_powersetCard.mp hs).2]

theorem uniform_subset (h₂ : 2 ≤ m) (hm : m ≤ Fintype.card A) (b : A → A → ℝ) :
    (∑ s ∈ powersetCard m (univ : Finset A), pairMean (fun i j : s => b i j)) /
      (powersetCard m (univ : Finset A)).card = pairMean b := by
  have hA := h₂.trans hm
  have hpc : (0 : ℝ) < (powersetCard m (univ : Finset A)).card := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by simpa using hm :
      m ≤ (univ : Finset A).card))
  have heq : pairSum (fun _ _ : A => pairMean b) = pairSum b :=
    (div_left_inj' (norm_pos hA).ne').mp (pairMean_unif hA (pairMean b))
  rw [div_eq_iff hpc.ne', total_subset_means hm, ← heq,
    ← total_subset_means hm (fun _ _ : A => pairMean b)]
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun s hs => ?_
  exact pairMean_unif (by rw [Fintype.card_coe, (mem_powersetCard.mp hs).2]; exact h₂) _

/-- The expected linked-color count is unchanged by the independent choice
of a uniform m-subset of inside colors. -/
theorem uniform_subset_C [Fintype X] [Fintype T] [DecidableEq T]
    (h₂ : 2 ≤ m) (hm : m ≤ Fintype.card A) (a : X → A → Option T) :
    (∑ s ∈ powersetCard m (univ : Finset A), C (fun ξ (i : s) => a ξ i)) /
      (powersetCard m (univ : Finset A)).card = C a :=
  uniform_subset h₂ hm (fun i j => ∑ ξ, linked (a ξ) i j)

end
end V6.Loss
