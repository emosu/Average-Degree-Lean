import V6.FailPairRaw

/-! Put the table losses into the terminal sets determined by the
sweep experiment. The terms on the right no longer mention the
choice of padded colors or any opening bans. -/
namespace V6.FailWalk
open Color Finset Row DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} {D : ℕ} {P : Color V D} {x y w t : V}
    {d g i j η : Fin D} {A I N H K : Finset (Fin D)}
    {Z : Finset V} {W : V → Finset (Fin D)}
    {opened : Fin D → Fin D → Prop}

variable [Fintype V]

def tableHits (P : Color V D) (x t : V) (I : Finset (Fin D)) (g d : Fin D) :=
  I.offDiag.filter fun p => t ∈ Direct.lastTwo (P.sweep x p.1 d) x g p.1 p.2

theorem second_sub (ins : I ⊆ P.missing x) (edge : P.edge w t g) (md : P.miss t d)
    (gd : g ∉ P.missing x) (dd : d ∉ P.missing x) :
    second P x w t I g d ⊆ tableHits P x t I g d := by
  intro p hp
  obtain ⟨diag,ng,nt⟩ := mem_filter.mp hp
  obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp diag
  have tx : t ≠ x := by rintro rfl; exact dd (mem_missing.mpr md)
  have bad : t ∈ Direct.bad P x g d p.1 {p.1,p.2} :=
    mem_filter.mpr ⟨mem_univ _,tx,md,w,∅,∅,edge,not_mem_empty _,not_mem_empty _,
      disjoint_empty_right _,nt⟩
  have b := Direct.both_outside (ins hi) (ins hj) gd dd ne.symm bad
  exact mem_filter.mpr ⟨diag,(mem_union.mp b).resolve_left
    (fun hm => ng (mem_filter.mpr ⟨hi,(mem_filter.mp hm).2⟩))⟩

theorem fixed_charge_last (fl : Fails P x y η true A I Z W)
    (hm : 11 ≤ I.card) (ch : Charged P x w t I g d opened)
    (edge : P.edge w t g) (md : P.miss t d)
    (gd : g ∉ P.missing x) (dd : d ∉ P.missing x) :
    let M := (I.card:ℝ)
    let f := ((first P x t I d).card:ℝ)
    let s := 1/(M-1)
    Weights.R₀ s ≤ (1-Weights.ω s)*(f/M) +
      rate I (tableHits P x t I g d) + Weights.B s*rate I (third P x w t I g d opened) +
      credit M f (Weights.B s) (d ∈ P.forcedSet true A Z W) := by
  have mr : 11 ≤ (I.card:ℝ) := by exact_mod_cast hm
  have ins : I ⊆ P.missing x := fl.inside ▸ fl.subset
  have le : rate I (second P x w t I g d) ≤ rate I (tableHits P x t I g d) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (second_sub ins edge md gd dd)))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  refine (fixed_charge fl hm ch).trans ?_
  dsimp only
  linarith only [le]

end
end V6.FailWalk
