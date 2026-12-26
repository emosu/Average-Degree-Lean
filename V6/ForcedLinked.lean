import V6.LossSubset

/-! The exact finite linked-color inequalities for Lemma 6.2. -/
namespace V6.Loss
open Finset
noncomputable section
variable {X A T : Type*} [Fintype X] [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]

omit [Fintype A] [DecidableEq A] in
theorem linked_nonneg (a : A → Option T) (i j : A) : 0 ≤ linked a i j := by
  cases h : a i with
  | none => rw [linked_none a h]
  | some t =>
    rw [linked_some a h]
    split <;> norm_num

private theorem marginal (hA : 2 ≤ Fintype.card A) (B : Finset A) :
    pairMean (fun i _ : A => if i ∈ B then 1 else 0) = (B.card:ℝ) / d A := by
  have h₀ := one_lt_d hA
  have hp : 0 < d A := by linarith
  have h₁ : 0 < d A - 1 := by linarith
  rw [pairMean, pairSum_eq]
  have h : ∑ i : A, (if i ∈ B then (1:ℝ) else 0) = (B.card:ℝ) := by
    rw [sum_boole,filter_mem_eq_inter,univ_inter]
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum,h,norm]
  rw [show (Fintype.card A:ℝ) = d A from rfl]
  field_simp
  ring

theorem forced_C_bound (a : X → A → Option T) (S : Finset X)
    (hA : 2 ≤ Fintype.card A) (r : ℕ)
    (hs : ∀ ξ ∈ S, ∃ t : T, ∃ B : Finset A, B.card ≤ r ∧ ∀ i, i ∉ B → a ξ i = some t) :
    (S.card:ℝ) ≤ C a + 2*(r:ℝ)*(Fintype.card X:ℝ)/(Fintype.card A:ℝ) := by
  have hp : 0 < d A := lt_trans zero_lt_one (one_lt_d hA)
  have hξ (ξ : X) (h : ξ ∈ S) : 1 ≤ pairMean (linked (a ξ)) + 2*(r:ℝ)/d A := by
    obtain ⟨t,B,hB,ha⟩ := hs ξ h
    let f := fun (i _ : A) => if i ∈ B then (1:ℝ) else 0
    have hb := marginal hA B
    have hb' : pairMean (fun i j : A => f j i) = (B.card:ℝ) / d A :=
      (pairMean_comm f).trans hb
    have hpoint (i j : A) (_ : i ≠ j) : 1 ≤ linked (a ξ) i j + f i j + f j i := by
      have hnn := linked_nonneg (a ξ) i j
      by_cases hi : i ∈ B
      · by_cases hj : j ∈ B <;> simp only [f,hi,hj,if_true,if_false] <;> linarith
      by_cases hj : j ∈ B
      · simp only [f,hi,hj,if_true,if_false]
        linarith
      rw [linked_some (a ξ) (ha i hi), if_pos (ha j hj)]
      simp [f,hi,hj]
    have hm := pairMean_mono hA (b := fun _ _ => 1)
      (c := fun i j => linked (a ξ) i j + f i j + f j i) hpoint
    rw [pairMean_unif hA, pairMean_add (fun i j => linked (a ξ) i j + f i j)
      (fun i j => f j i), pairMean_add (linked (a ξ)) f, hb', show pairMean f = _ from hb] at hm
    have hbr := div_le_div_of_nonneg_right (Nat.cast_le.mpr hB : (B.card:ℝ) ≤ r) hp.le
    rw [mul_div_assoc]
    linarith only [hm,hbr]
  have hl : (∑ ξ ∈ S, pairMean (linked (a ξ))) ≤ C a := by
    rw [C_sum]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro ξ _ _
    rw [←pairMean_unif hA 0]
    exact pairMean_mono hA (fun i j _ => linked_nonneg _ i j)
  have hsum := sum_le_sum hξ
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  have hk := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ S) : (S.card:ℝ) ≤ Fintype.card X)
    (by positivity : 0 ≤ 2*(r:ℝ)/d A)
  have he : 2*(r:ℝ)*(Fintype.card X:ℝ)/(Fintype.card A:ℝ) =
      (Fintype.card X:ℝ)*(2*(r:ℝ)/d A) := by unfold d; ring
  rw [he]
  exact hsum.trans (add_le_add hl hk)

/-- Fixed range, applied to the restriction of a to the unreserved colors. -/
theorem forced_C_fixed (a : X → A → Option T) (S : Finset X)
    (hA : 2 ≤ Fintype.card A)
    (hs : ∀ ξ ∈ S, ∃ t : T, ∀ i : A, a ξ i = some t) :
    (S.card:ℝ) ≤ C a := by
  have h := forced_C_bound a S hA 0 (by
    intro ξ hξ
    obtain ⟨t,ht⟩ := hs ξ hξ
    exact ⟨t,∅,by simp,fun i _ => ht i⟩)
  simpa using h

/-- A single exceptional label, which may be absent. -/
theorem forced_C_one (a : X → A → Option T) (S : Finset X)
    (hA : 2 ≤ Fintype.card A)
    (hs : ∀ ξ ∈ S, ∃ t : T, ∃ bad : Option A, ∀ i : A, some i ≠ bad → a ξ i = some t) :
    (S.card:ℝ) ≤ C a + 2*(Fintype.card X:ℝ)/(Fintype.card A:ℝ) := by
  have h := forced_C_bound a S hA 1 (by
    intro ξ hξ
    obtain ⟨t,bad,ht⟩ := hs ξ hξ
    cases bad with
    | none => exact ⟨t,∅,by simp,fun i _ => ht i (by simp)⟩
    | some b => exact ⟨t,{b},by simp,fun i hi => ht i (by simpa using hi)⟩)
  simpa using h

end
end V6.Loss
