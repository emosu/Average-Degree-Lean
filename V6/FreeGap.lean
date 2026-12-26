import V6.FreeGapWitness

/-! Equation (freegap), before averaging and scaling. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y z t v : V}
    {a c e : Fin D} {F : Finset (Fin D)} {S : Finset V} {W : V → Finset (Fin D)}

theorem FailsAt.price (h : P.Blank x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) (hw : FailsAt P x y e z F)
    {β : ℝ} (hb : 1/4 ≤ β) :
    β * (P.missing z).card + ((F \ P.missing z).card : ℝ) / 4 ≤
      β * (strongAt P x z e).card +
        (β+1/4) * (if z ∉ P.marks x y then 1 else 0) := by
  by_cases mz : z ∈ P.marks x y
  · simp [mz,hw.empty mz,mark_strongAt h he hk mz]
  rw [if_pos mz,mul_one]
  have sub : P.missing z \ strongAt P x z e ⊆ F ∩ P.missing z :=
    subset_inter (hw.contains h he hk) sdiff_subset
  have cap := card_le_card sub
  have p := card_sdiff_add_card_eq_card (strongAt_miss (z := z) (e := e) hk)
  have s := card_sdiff_add_card_inter F (P.missing z)
  have k := hw.card
  have one := hw.one h he hk
  by_cases nil : (P.missing z \ strongAt P x z e).card = 0
  · have eq : (P.missing z).card = (strongAt P x z e).card := by omega
    have b : ((F \ P.missing z).card : ℝ) ≤ 2 := by exact_mod_cast
      (by omega : (F \ P.missing z).card ≤ 2)
    rw [eq]
    linarith
  have eq : (P.missing z).card = (strongAt P x z e).card + 1 := by omega
  have b : ((F \ P.missing z).card : ℝ) ≤ 1 := by exact_mod_cast
    (by omega : (F \ P.missing z).card ≤ 1)
  rw [eq,Nat.cast_add,Nat.cast_one]
  linarith

theorem freegap (h : P.Blank x y) (he : P.miss y e) (hk : 13 ≤ (P.missing x).card)
    (hw : ∀ z ∈ Z P x y e, FailsAt P x y e z (W z)) {β : ℝ} (hb : 1/4 ≤ β) :
    (∑ z ∈ Z P x y e, (β * (P.missing z).card + ((W z \ P.missing z).card : ℝ) / 4)) ≤
      β * (strong P x e (Z P x y e)).card + (β+1/4) * (Z P x y e \ P.marks x y).card := by
  have b := sum_le_sum (s := Z P x y e) fun z hz => (hw z hz).price h he hk hb
  have eq : ((Z P x y e).filter (· ∉ P.marks x y)) = Z P x y e \ P.marks x y := by
    ext
    simp
  apply b.trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_boole,eq,strong_card hk,Nat.cast_sum]

end
end V6.DCount
