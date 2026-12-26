import V6.FailBias
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype V] [DecidableEq J] in
theorem freq_pos (a : J → Option V) (t : V) : 0 ≤ freq a t := by
  rw [freq_eq_card]
  unfold d
  positivity

omit [DecidableEq J] in
theorem total_freq (a : J → Option V) : ∑ t, freq a t ≤ 1 := by
  have count (i : J) : ∑ t, hit a i t ≤ 1 := by
    cases h : a i with
    | none => simp [hit,h]
    | some u => simp [hit,h]
  simp only [freq, ← Finset.sum_div]
  rw [sum_comm]
  have hc := sum_le_sum (s:=univ) (fun i _ => count i)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
  by_cases hp : 0 < d J
  · exact (div_le_one hp).mpr hc
  · rw [le_antisymm (not_lt.mp hp) (by unfold d; positivity),div_zero]
    exact zero_le_one

omit [DecidableEq J] in
theorem freq_cap (a : J → Option V) (t : V) : freq a t ≤ 1 :=
  (single_le_sum (fun t _ => freq_pos a t) (mem_univ t)).trans (total_freq a)

theorem freq_squares (h : 2 ≤ Fintype.card J) (a : J → Option V) :
    (∑ t, (freq a t)^2) ≤ pairMean (linked a) + 1/d J := by
  have hd : 0 < d J := lt_trans zero_lt_one (one_lt_d h)
  have p : 0 ≤ pairMean (linked a) := by
    rw [← pairMean_unif h 0]
    exact pairMean_mono h (fun i j _ => linked_nonneg _ i j)
  have eq := pair_identity h (fun _ : Unit => a)
  rw [C_sum] at eq
  simp only [Fintype.sum_unique, sum_sub_distrib, ← sum_div] at eq
  linarith only [eq,div_le_div_of_nonneg_right (total_freq a) hd.le,
    mul_nonneg (one_div_pos.mpr hd).le p]

theorem forced_high (fail : Fails P x y η false A I Z W) (ha : 2 ≤ A.card)
    (hx : ξ ∈ P.forcedSet false A Z W) :
    1-2/d ↥A ≤ ∑ t, freq (P.pathRecord x A ξ) t ^ 2 := by
  obtain ⟨u,hu,hv⟩ := mem_biUnion.mp hx
  obtain ⟨out,E,small,works⟩ := fail.endpoints hu hv
  let a := P.pathRecord x A ξ
  let S := univ.filter fun i : A => a i = some u
  have card : A.card ≤ S.card + 1 := by
    have sc : A \ E ⊆ S.image Subtype.val := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
      refine mem_image.mpr ⟨⟨i,h₁⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      simp only [a,pathRecord,if_neg out]
      exact works i ((fail.all rfl).symm ▸ h₁) h₂
    have u' := (card_le_card sc).trans card_image_le
    have : A.card - E.card ≤ (A \ E).card := le_card_sdiff _ _
    simp at small
    omega
  have hd : 0 < d ↥A := by unfold d; rw [Fintype.card_coe]; exact_mod_cast (by omega : 0 < A.card)
  have main : 1-1/d ↥A ≤ freq a u := by
    rw [freq_eq_card,show 1 - 1/d ↥A = (d ↥A - 1)/d ↥A by rw [sub_div,div_self hd.ne'], div_le_div_iff_of_pos_right hd]
    change d ↥A-1 ≤ (S.card:ℝ)
    rw [d,Fintype.card_coe,sub_le_iff_le_add]
    exact_mod_cast card
  have p : 1-2/d ↥A ≤ (freq a u)^2 := by
    rw [show (2:ℝ) / d ↥A = 2*(1/d ↥A) by ring]
    linarith only [main,sq_nonneg (freq a u - 1)]
  exact p.trans (single_le_sum (f:=fun t => freq a t ^ 2) (fun _ _ => sq_nonneg _) (mem_univ u))

end
end V6.FailWalk