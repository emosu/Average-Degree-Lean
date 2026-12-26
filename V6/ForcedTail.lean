import V6.ForcedWitness
import V6.Forced
import V6.Price
import Mathlib.Tactic.Linarith

/-! Deterministic price estimate at a blank in the unbounded-deficiency case. -/
namespace V6.Color
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y : V}
  {η : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {β : ℝ}

theorem Fails.witness_empty (h : Fails P x y η false A I Z W)
    (sub : P.marks x y ⊆ Z) : ∀ z ∈ P.marks x y, W z = ∅ := by
  intro z hz
  obtain ⟨a,e,_,_,m,_⟩ := h.atZ z (sub hz)
  obtain ⟨b,mb,eb⟩ := (mem_filter.mp hz).2
  exact (m ((P.uniq eb e) ▸ mb)).1

private theorem singlePrice (h : Fails P x y η false A I Z W)
    (lo : 0 ≤ β) (hi : β ≤ 1) {z} (hz : z ∈ Z) :
    price β (D - P.deg x y z) ≤ ((P.forcedAt false A W z).card : ℝ) +
      if (W z ∩ P.missing z).Nonempty then β else 0 := by
  obtain ⟨a,e,_⟩ := h.atZ z hz
  have zx : z ≠ x := by rintro rfl; exact h.blank.empty ⟨_,P.symm e⟩
  have zy : z ≠ y := (adj_ne (P := P) (u := y) (v := z) ⟨_,e⟩).symm
  rw [← missing_card_other zx zy]
  have le : (W z ∩ P.missing z).card ≤ 1 :=
    (card_le_card inter_subset_left).trans (h.size z hz)
  have add : ((P.forcedAt false A W z).card : ℝ) + ((W z ∩ P.missing z).card : ℝ) =
      ((P.missing z).card : ℝ) := by
    rw [inter_comm]
    exact_mod_cast (show (P.forcedAt false A W z).card + (P.missing z ∩ W z).card =
      (P.missing z).card from card_sdiff_add_card_inter _ _)
  unfold price
  split
  · apply add_nonneg (Nat.cast_nonneg _)
    split
    · exact lo
    · exact le_rfl
  split
  · have le' : ((W z ∩ P.missing z).card : ℝ) ≤ 1 := by exact_mod_cast le
    linarith only [add, le']
  · rename_i no
    have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp no)
    rw [zero,Nat.cast_zero] at add
    linarith only [add,hi]

theorem Fails.price_sum (h : Fails P x y η false A I Z W)
    (hI : 2 < I.card) (lo : 0 ≤ β) (hi : β ≤ 1) :
    ∑ z ∈ Z, price β (D - P.deg x y z) ≤
      ((P.forcedSet false A Z W).card : ℝ) + β * (P.paid Z W).card := by
  have total := sum_le_sum (s := Z) (fun _ hz => singlePrice h lo hi hz)
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at total
  rw [h.count hI, Nat.cast_sum, mul_comm β]
  exact total

/-- Price at unbounded roots, with the exact subtraction for seen witnesses
and with no limiting error at this stage. -/
theorem Fails.unbounded (h : Fails P x y η false A I Z W) (hd : P.deg x y x ≤ D)
    (sub : P.marks x y ⊆ Z) (hI : 2 < I.card) (lo : 0 ≤ β) (hi : β ≤ 1) :
    ∑ z ∈ Z, price β (D - P.deg x y z) ≤
      ((P.forcedSet false A Z W).card : ℝ) +
        β * ((Z.card : ℝ) - (P.seen Z W).card - (D - P.deg x y x + 1 : ℕ)) := by
  refine (h.price_sum hI lo hi).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ lo) _)
  have a := witness_count h.blank hd sub h.size (h.witness_empty sub)
  have r := Nat.cast_le (α := ℝ) |>.mpr a
  rw [Nat.cast_add, Nat.cast_add] at r
  linarith only [r]

theorem Fails.marks_only (h : Fails P x y η false A I Z W)
    (empty : ∀ z ∈ Z, W z = ∅) (hI : 2 < I.card) (lo : 0 ≤ β) (hi : β ≤ 1) :
    ∑ z ∈ Z, price β (D - P.deg x y z) ≤ ((P.forcedSet false A Z W).card : ℝ) := by
  simpa only [paid_zero P empty,Nat.cast_zero,mul_zero,add_zero] using h.price_sum hI lo hi

end
end V6.Color

