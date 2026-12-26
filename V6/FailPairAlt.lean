import V6.FailPairCount

/-! Negating the two actual lists' flexibility criterion yields either
few pairs, many first losses, or the exact exceptional case. -/
namespace V6.FailWalk
open Color Finset Row DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} {D : ℕ} {P : Color V D} {x y w t : V}
    {d g i j η : Fin D} {A I N H K : Finset (Fin D)}
    {Z : Finset V} {W : V → Finset (Fin D)}
    {opened : Fin D → Fin D → Prop}

theorem Restricted.alternatives [Fintype V]
    (h : Restricted P x w t I H K N g d) (ins : I ⊆ P.missing x) :
    (pairs P x w t H K N g d).card + 3 ≤ I.card ∨
    I.card ≤ (first P x t I d).card + 6 ∨
    (I.card = (first P x t I d).card + 7 ∧ (pairs P x w t H K N g d).card ≤ 10) := by
  let U := entries P x t H N d
  let E := pairs P x w t H K N g d
  let F := first P x t I d
  have pad := h.pad
  have le : N.card ≤ U.card + F.card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card (h.entries_sub ins)) _)
  change E.card + 3 ≤ I.card ∨ I.card ≤ F.card + 6 ∨ (I.card = F.card + 7 ∧ E.card ≤ 10)
  by_cases ec : E.card + 3 ≤ I.card
  · exact .inl ec
  by_cases fc : I.card ≤ F.card + 6
  · exact .inr (.inl fc)
  have many : N.card ≤ E.card := by omega
  have five : 5 ≤ U.card := by omega
  have exact5 : U.card = 5 := by
    by_contra ne
    exact h.no ⟨five,many,fun c => (ne c).elim⟩
  have sub : E ⊆ U.powersetCard 2 := by
    intro S hs
    have inc : S ⊆ U := by
      by_contra no
      exact h.no ⟨five,many,fun _ => ⟨S,hs,no⟩⟩
    exact mem_powersetCard.mpr ⟨inc,(mem_powersetCard.mp (mem_filter.mp hs).1).2⟩
  have bd := card_le_card sub
  rw [card_powersetCard,exact5] at bd
  exact .inr (.inr ⟨by omega,bd⟩)

def rate (I : Finset (Fin D)) (C : Finset (Fin D × Fin D)) : ℝ :=
  (C.card:ℝ)/((I.card:ℝ)*(I.card-1))

theorem rate_nonneg (hm : 11 ≤ (I.card:ℝ)) (C : Finset (Fin D × Fin D)) :
    0 ≤ rate I C :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))

theorem rate_cancel (hm : 11 ≤ (I.card:ℝ)) (C : Finset (Fin D × Fin D)) :
    (I.card:ℝ)*(I.card-1)*rate I C = C.card :=
  mul_div_cancel₀ _ (mul_pos (by linarith) (by linarith)).ne'

theorem Mandatory.partner_bound (h : Mandatory P x w t I g d opened)
    (hm : 11 ≤ (I.card:ℝ)) :
    1-(first P x t I d).card/(I.card:ℝ) ≤
      rate I (second P x w t I g d) + rate I (third P x w t I g d opened) := by
  have m : 0 < (I.card:ℝ) := by linarith
  have n : 0 < (I.card:ℝ)-1 := by linarith
  have a := Nat.cast_le (α:=ℝ) |>.mpr h.count
  rw [card_rectangle,card_sdiff (first_sub _ _ _ _ _),
    Nat.cast_sub (card_le_card (first_sub _ _ _ _ _)),Nat.cast_add] at a
  unfold rate
  rw [← add_div,le_div_iff₀ (mul_pos m n),← mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ m.ne']
  exact a

theorem Restricted.partner_bound (h : Restricted P x w t I H K N g d)
    (hm : 11 ≤ (I.card:ℝ)) :
    ((I.card:ℝ)-2-(first P x t I d).card)*(I.card-3) ≤
      2*(pairs P x w t H K N g d).card+
        (I.card:ℝ)*(I.card-1)*rate I (second P x w t I g d) := by
  have a := Nat.cast_le (α:=ℝ) |>.mpr h.count
  rw [card_rectangle,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at a
  have low : (N.card:ℝ) ≤ (N \ first P x t I d).card + ((first P x t I d).card:ℝ) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=N) (t:=first P x t I d))
  have pad : (N.card:ℝ)+2 = I.card := by exact_mod_cast h.pad
  rw [rate_cancel hm]
  refine le_trans ?_ a
  rw [show (N.card:ℝ)-1 = (I.card:ℝ)-3 by linarith]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end
end V6.FailWalk
