import V6.EP
import V6.DMixFee

/-! Sum the endpoint-class bounds over the actual coloring space of a
blank. The distinguished colors and destinations may depend on the
coloring. The outside set is fixed as its definition uses only the
prescribed missing colors. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D k : ℕ} {P : Color V D} {x y : V}

theorem sample_N_le (hsize : (P.missing x).card = k) (Q : Space P x y) (c : Fin D) :
    (∑ t, N Q.val x c t) ≤ k := by
  have same : Q.val.missing x = P.missing x := by
    ext i
    rw [mem_missing,mem_missing,Q.property.2.1]
  exact (N_sum_le Q.val x c).trans ((congrArg card same).trans hsize).le

theorem sum_mixed_long (hsize : (P.missing x).card = k) (hk : 13 ≤ k) (O : Finset (Fin D)) :
    (∑ Q : Space P x y, ∑ c ∈ O, EP.mixed k 8 (N Q.val x c)) ≤
      Fintype.card (Space P x y) * (O.card * (k + 16*(k/(k-9)))) := by
  have u := sum_le_sum (s := (univ : Finset (Space P x y))) fun Q _ =>
    sum_le_sum (s := O) fun c _ => EP.mixed_long hk (sample_N_le hsize Q c)
  simpa only [sum_const,card_univ,smul_eq_mul] using u

theorem sum_mixed_short (hsize : (P.missing x).card = k) (hk : 4 ≤ k) (O : Finset (Fin D)) :
    (∑ Q : Space P x y, ∑ c ∈ O, EP.mixed k 1 (N Q.val x c)) ≤
      Fintype.card (Space P x y) * (O.card * (k + if k = 4 then 4 else 2)) := by
  have u := sum_le_sum (s := (univ : Finset (Space P x y))) fun Q _ =>
    sum_le_sum (s := O) fun c _ => EP.mixed_short hk (sample_N_le hsize Q c)
  simpa only [sum_const,card_univ,smul_eq_mul] using u

theorem sum_raw_long (hsize : (P.missing x).card = k) (hk : 13 ≤ k) (O : Finset (Fin D))
    (A : Space P x y → Finset V) :
    ((∑ Q : Space P x y, ∑ c ∈ O, EP.raw k 8 O.card (A Q).card (N Q.val x c) : ℕ) : ℝ)/k ≤
      ∑ Q : Space P x y, (O.card:ℝ)*(((O.card:ℝ)-1)*EP.Dk k + EP.theta k*(A Q).card) := by
  simp only [Nat.cast_sum,Finset.sum_div]
  apply sum_le_sum
  intro Q _
  rcases O.eq_empty_or_nonempty with rfl|pos
  · simp
  have bound := sum_le_sum (s := O) fun c _ =>
    EP.outside_long (o := O.card) (m := (A Q).card) hk (sample_N_le hsize Q c)
  rw [sum_const,nsmul_eq_mul,Nat.cast_sub (card_pos.mpr pos),Nat.cast_one] at bound
  exact bound

theorem sum_raw_short (hsize : (P.missing x).card = k) (hk : 4 ≤ k) (O : Finset (Fin D))
    (A : Space P x y → Finset V) (R : Space P x y → Finset (Fin D))
    (sub : ∀ Q, R Q ⊆ O) (strong : ∀ Q, ∀ c ∈ R Q, ∃ t, k-1 ≤ N Q.val x c t) :
    ((∑ Q : Space P x y, ∑ c ∈ O, EP.raw k 1 O.card (A Q).card (N Q.val x c) : ℕ) : ℝ)/k ≤
      ∑ Q : Space P x y, (((O.card:ℝ)-(R Q).card)*((O.card:ℝ)-1+EP.tau k*(A Q).card) +
        ((R Q).card:ℝ)*(2*((O.card:ℝ)-1)/k+(1-1/(k:ℝ))*(A Q).card)) := by
  simp only [Nat.cast_sum,Finset.sum_div]
  apply sum_le_sum
  intro Q _
  rcases O.eq_empty_or_nonempty with rfl|pos
  · have r := subset_empty.mp (sub Q)
    simp [r]
  have a := sum_le_sum (s := O \ R Q) fun c _ =>
    EP.outside_short (o := O.card) (m := (A Q).card) hk (sample_N_le hsize Q c)
  have b := sum_le_sum (s := R Q) fun c hc =>
    EP.outside_strong (o := O.card) (m := (A Q).card) hk (sample_N_le hsize Q c) (strong Q c hc)
  have u := add_le_add a b
  rw [sum_sdiff (sub Q),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.eq_sub_of_add_eq (card_sdiff_add_card_eq_card (sub Q)),Nat.cast_sub (card_le_card (sub Q)),
    Nat.cast_sub (card_pos.mpr pos),Nat.cast_one] at u
  exact u

end
end V6.DCount
