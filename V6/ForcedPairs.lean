import V6.Forced
import V6.ForcedLinked

/-!
Lemma 6.2, the linked-color bounds. In the fixed range the failure set
and its witnesses can depend on the sampled subset. In the unbounded
range the loss in the normalized inequality is at most 2/|A|.
-/
namespace V6.Color
open Finset Loss
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D}
    {x y : V} {η : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
    {W : V → Finset (Fin D)}

/-- We may sum over the full palette by giving all the inside colors
a star in every column. -/
def pathRecord (P : Color V D) (x : V) (A : Finset (Fin D))
    (ξ : Fin D) (i : A) : Option V :=
  if ξ ∈ A then none else P.record x i.val ξ

theorem Fails.linked_unbounded (h : Fails P x y η false A I Z W) (ha : 2 ≤ A.card) :
    ((P.forcedSet false A Z W).card : ℝ) ≤
      C (P.pathRecord x A) + 2*(D : ℝ) / A.card := by
  have hp : 2 ≤ Fintype.card A := by rwa [Fintype.card_coe]
  have hb := forced_C_bound (P.pathRecord x A) (P.forcedSet false A Z W) hp 1
  simp only [Fintype.card_fin,Fintype.card_coe,Nat.cast_one,mul_one] at hb
  apply hb
  intro ξ hξ
  obtain ⟨z,hz,hm⟩ := mem_biUnion.mp hξ
  obtain ⟨hout,E,hE,he⟩ := h.endpoints hz hm
  let B := univ.filter (fun i : A => i.val ∈ E)
  refine ⟨z,B,?_,?_⟩
  · apply card_le_one.mpr
    intro i hi j hj
    exact Subtype.ext (card_le_one.mp hE _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2)
  intro i hi
  rw [pathRecord, if_neg hout]
  exact he i.val ((h.all rfl).symm ▸ i.property)
    (fun g => hi (mem_filter.mpr ⟨mem_univ i,g⟩))

/-- The reserve is the complement in A of the set S of unreserved labels.
The types in the expectation retain membership in the ambient palette A. -/
def labels {A : Finset (Fin D)} (S : Finset A) : Finset (Fin D) :=
  S.image Subtype.val

theorem Fails.linked_fixed_one {S : Finset A}
    (h : Fails P x y η true A (labels S) Z W) (hs : 2 ≤ S.card) :
    ((P.forcedSet true A Z W).card : ℝ) ≤
      C (fun ξ (i : S) => P.pathRecord x A ξ i.val) := by
  apply forced_C_fixed _ _ (by rwa [Fintype.card_coe])
  intro ξ hξ
  obtain ⟨z,hz,hm⟩ := mem_biUnion.mp hξ
  obtain ⟨hout,E,hE,he⟩ := h.endpoints hz hm
  have heq : E = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hE)
  refine ⟨z,fun i => ?_⟩
  rw [pathRecord,if_neg hout]
  exact he i.val.val (mem_image.mpr ⟨i.val,i.property,rfl⟩) (by simp [heq])

/-- A fixed coloring and a uniform independent three-element reserve. -/
theorem linked_fixed (ha : 5 ≤ A.card)
    (Zₛ : Finset A → Finset V) (Wₛ : Finset A → V → Finset (Fin D))
    (h : ∀ S ∈ powersetCard (A.card-3) (univ : Finset A),
        Fails P x y η true A (labels S) (Zₛ S) (Wₛ S)) :
    (∑ S ∈ powersetCard (A.card-3) (univ : Finset A),
        ((P.forcedSet true A (Zₛ S) (Wₛ S)).card : ℝ)) /
        (powersetCard (A.card-3) (univ : Finset A)).card ≤
      C (P.pathRecord x A) := by
  have h₂ : 2 ≤ A.card-3 := by omega
  have hu : A.card-3 ≤ Fintype.card A := by rw [Fintype.card_coe]; omega
  rw [← uniform_subset_C h₂ hu (P.pathRecord x A)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun S hs => ?_
  exact (h S hs).linked_fixed_one (by rwa [(mem_powersetCard.mp hs).2])

end
end V6.Color
