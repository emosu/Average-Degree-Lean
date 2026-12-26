import V6.InitialNumericSets

/-! Summation over all failures and over marks at a single coloring.
The terms involving the strong-color count are kept for the saving. -/
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P : Color V D}
  {x y z : V} {e : Fin D} {F : Finset (Fin D)} {α β : ℝ}

variable {W : V → Finset (Fin D)} {J T : V → ℝ}

theorem sum_Z (f : Frame G P x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) (hw : ∀ z ∈ Z P x y e, FailsAt P x y e z (W z))
    (ha : 0 ≤ α - 11*(1/(D:ℝ))) (hb : 1/4 ≤ β)
    (cost : ∀ z ∈ Z P x y e,
      J z ≤ T z / (D:ℝ)^2 + A D (G.deg x) (P.missing x).card 2 α +
        (G.p D z:ℝ)/D + (W z).card*(α-11*(1/(D:ℝ))) + ((W z \ P.missing z).card:ℝ)/4) :
    (∑ z ∈ Z P x y e, (J z + β * G.p D z)) ≤
      (∑ z ∈ Z P x y e, T z) / (D:ℝ)^2 +
      (Z P x y e).card * A D (G.deg x) (P.missing x).card 2 α +
      ((P.outside x e).card:ℝ)/D +
      (2*(α-10*(1/(D:ℝ)))+1/4+β)*(Z P x y e \ P.marks x y).card +
      β*(Saving.R P x e (Z P x y e) ((P.missing x).card - 2)).card := by
  have c := sum_le_sum cost
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,← sum_mul] at c
  have b := freegap_graph f he hk hw hb
  rw [sum_add_distrib,← sum_div] at b
  have p := div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (Z_missing_sum f he hk hw)) (Nat.cast_nonneg (α := ℝ) D)
  rw [Nat.cast_sum,Nat.cast_add,add_div] at p
  have w := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (Z_witness_sum hw)) ha
  rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] at w
  have nz : 0 ≤ ((Z P x y e \ P.marks x y).card:ℝ) / D := by positivity
  rw [sum_add_distrib]
  simp only [div_eq_mul_inv] at c b p w nz ⊢
  linarith only [c,b,p,w,nz]

theorem sum_marks (f : Frame G P x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card)
    (cost : ∀ z ∈ P.marks x y,
      J z ≤ T z / (D:ℝ)^2 + A D (G.deg x) (P.missing x).card 1 α + (G.p D z:ℝ)/D) :
    (∑ z ∈ P.marks x y, (J z + (G.p D z:ℝ)/4)) ≤
      (∑ z ∈ P.marks x y, T z) / (D:ℝ)^2 +
      (P.missing x).card * A D (G.deg x) (P.missing x).card 1 α +
      ((P.outside x e).card:ℝ)/D +
      ((Saving.R P x e (P.marks x y) ((P.missing x).card - 1)).card:ℝ)/4 := by
  have c := sum_le_sum cost
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,marks_card f.B] at c
  have u := strong_bound P x e (P.marks x y)
  rw [strong_marks_p f he hk] at u
  have p := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr u)
    (Nat.cast_nonneg (α := ℝ) D)
  rw [Nat.cast_sum] at p
  rw [sum_add_distrib,← sum_div,R_marks_size f he hk,Nat.cast_sum]
  exact add_le_add (c.trans (add_le_add le_rfl p)) le_rfl

end
end V6.DCount.Initial
