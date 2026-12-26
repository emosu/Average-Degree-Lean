import V6.DShortYBase

/-! The first estimate in the proof of Lemma 4.2.
Each missing color charged by a failed vertex belongs to only one
such vertex. -/
namespace V6.DCount
open Color Graph Graph.Chain Finset ShortY
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z t : V} {e c : Fin D}

theorem shortY (_h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hk : 4 ≤ (P.missing x).card) (b : V → ℝ) (ub : ∀ t, b t ≤ 9)
    (cap : ∀ t, b t ≤ ((G.p D t - 2 : ℕ) : ℝ)) :
    ∃ R ⊆ P.outside x e, (∀ c ∈ R, ∃ t, (P.missing x).card - 1 ≤ N P x c t) ∧
      (∑ t ∈ G.N y, b t) ≤ 9 * ((shortV P x y e).card : ℝ) + R.card := by
  let S := G.N y ∩ sent P x y e
  let Z := G.N y \ S
  let B := fun z => largeAt P x z e
  let R := Z.biUnion B
  have dis : Set.PairwiseDisjoint (↑Z : Set V) B := by
    intro z _ t _ ne
    apply disjoint_left.mpr
    intro c hz ht
    have a : (P.missing x).card - 1 ≤ N P x c z := (mem_filter.mp hz).2
    have q : (P.missing x).card - 1 ≤ N P x c t := (mem_filter.mp ht).2
    have tt : t ∈ EP.big (P.missing x).card 1 (N P x c) :=
      mem_filter.mpr ⟨mem_univ _,by omega⟩
    rw [EP.big_single hk (N_sum_le P x c) a,mem_singleton] at tt
    exact ne tt.symm
  have sent_le : (∑ t ∈ S, b t) ≤ 9 * ((shortV P x y e).card : ℝ) := by
    have q := sum_le_sum (s := S) (fun t _ => ub t)
    rw [sum_const,nsmul_eq_mul,mul_comm] at q
    have c := (card_le_card (show S ⊆ sent P x y e from inter_subset_right)).trans
      (sent_bound P x he)
    exact q.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr c) (by norm_num))
  have rest : (∑ t ∈ Z, b t) ≤ (R.card : ℝ) := by
    rw [show R.card = ∑ z ∈ Z,(B z).card from card_biUnion dis,Nat.cast_sum]
    apply sum_le_sum
    intro z hz
    obtain ⟨u,v⟩ := mem_sdiff.mp hz
    have no : z ∉ sent P x y e := fun g => v (mem_inter.mpr ⟨u,g⟩)
    exact (cap z).trans (Nat.cast_le.mpr (pay f he u no))
  refine ⟨R,?_,?_,?_⟩
  · intro c hc
    obtain ⟨z,_,hv⟩ := mem_biUnion.mp hc
    exact (mem_filter.mp hv).1
  · intro c hc
    obtain ⟨z,_,hv⟩ := mem_biUnion.mp hc
    exact ⟨z,(mem_filter.mp hv).2⟩
  · rw [← sum_sdiff (show S ⊆ G.N y from inter_subset_left),add_comm]
    exact add_le_add sent_le rest

end
end V6.DCount
