import V6.ConcentrationMean
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The simultaneous tail estimate completes Lemma 6.1. The absolute constant
is left explicit so that no asymptotic hypotheses enter the Lean theorem.
-/
namespace V6.Color
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type} {Δ : ℕ} {P : Color V Δ} {x y : V}

private theorem exp_growth (r : ℝ) (h : 0 < r) :
    (r/768)^24 ≤ exp (r/32) := by
  have hl : r/768 ≤ exp (r/768) := by linarith only [add_one_le_exp (r/768)]
  refine le_trans (pow_le_pow_left₀ (by positivity) hl 24) ?_
  rw [← exp_nat_mul]
  apply le_of_eq
  congr 1
  norm_num
  ring

private theorem separation (Q : Color V Δ) {S : Finset V} (hs : S.card ≤ Δ)
    (r : ℝ) (hr : 4 ≤ r) (hc : r^3 = Δ) (i j : Fin Δ)
    (hd : r^2 < Q.missesOn S i - Q.missesOn S j) :
    (Δ : ℝ)^8 / 768^24 ≤ Q.allTilt S (1/(4*r)) := by
  have hp : 0 < r := by linarith
  have hm : 1/(4*r) * Q.missesOn S i ≤ r^2/4 := by
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_iff₀ (by positivity : 0 < 4*r)).mpr
    linarith only [hc, misses_le hs Q i]
  have hb : r^2 / 2 ≤ Q.imbalance S i j (1/(4*r)) := by
    unfold imbalance
    linarith only [hd, hm, (show 16 ≤ r^2 by nlinarith)]
  have hu : r / 32 ≤ (1/(4*r))/4 * Q.imbalance S i j (1/(4*r)) := by
    rw [show (1/(4*r))/4 * Q.imbalance S i j (1/(4*r)) =
      Q.imbalance S i j (1/(4*r)) / (16*r) by ring]
    apply (le_div_iff₀ (by positivity : 0 < 16*r)).mpr
    linarith only [hb]
  refine le_trans ?_ (tilt_le_allTilt Q S i j _)
  unfold tilt
  rw [← hc, ← pow_mul, show 3*8=24 from rfl, ← div_pow]
  exact (exp_growth r hp).trans (exp_le_exp.mpr hu)

/-- Failure of the simultaneous bound on the absolute differences. -/
def outliers [Fintype V] (P : Color V Δ) (x y : V) (S : Finset V) :
    Finset (Space P x y) :=
  univ.filter fun Q => ∃ i j, (Δ : ℝ)^(2/3 : ℝ) <
    |Q.val.missesOn S i - Q.val.missesOn S j|

private theorem cube_root (hd : 64 ≤ Δ) :
    ∃ r : ℝ, 4 ≤ r ∧ r^3 = Δ ∧ r^2 = (Δ : ℝ)^(2/3 : ℝ) := by
  let r := (Δ : ℝ)^(1/3 : ℝ)
  have hp : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have he : r^3 = Δ := by
    unfold r
    rw [← rpow_mul_natCast hp]
    norm_num
  refine ⟨r, ?_, he, ?_⟩
  · have hd' : (64 : ℝ) ≤ Δ := by exact_mod_cast hd
    have hpos : 0 ≤ r := rpow_nonneg hp _
    by_contra! hn
    have hh := pow_lt_pow_left₀ hn hpos (show (3 : ℕ) ≠ 0 by decide)
    linarith
  · unfold r
    rw [← rpow_mul_natCast hp]
    norm_num


/-- Lemma 6.1, probability of any exceptional ordered pair is O(Δ⁻⁶). -/
theorem lemma_6_1_tail [Fintype V] (h : Blank P x y) (w : V) (hd : 64 ≤ Δ) :
    (((P.outliers x y (P.allNbr x y w)).card : ℝ) / Fintype.card (Space P x y)) ≤
      768^24 / (Δ : ℝ)^6 := by
  obtain ⟨r,hr,hc,hs⟩ := cube_root hd
  let S := P.allNbr x y w
  let E := P.outliers x y S
  let e := 1/(4*r)
  have hp : 0 < r := by linarith
  have h₀ : 0 ≤ e := by unfold e; positivity
  have h₁ : e ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4*r)).mpr (by linarith)
  have hD : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hΩ : (0 : ℝ) < Fintype.card (Space P x y) := by exact_mod_cast Fintype.card_pos
  have hh (Q : Space P x y) (hq : Q ∈ E) : (Δ : ℝ)^8 / 768^24 ≤ Q.val.allTilt S e := by
    obtain ⟨i,j,hij⟩ := (mem_filter.mp hq).2
    have ha : r^2 < |Q.val.missesOn S i - Q.val.missesOn S j| := hs ▸ hij
    rcases lt_abs.mp ha with hu | hu
    · exact separation Q.val (allNbr_card h w) r hr hc i j hu
    · exact separation Q.val (allNbr_card h w) r hr hc j i (by linarith only [hu])
  have hsum : (E.card : ℝ) * ((Δ : ℝ)^8 / 768^24) ≤
      (Δ : ℝ)^2 * Fintype.card (Space P x y) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum hh) ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_) (allTilt_le h₀ h₁ S)
    intro Q _ _
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => (tilt_pos _ _ _ _ _).le
  rw [← mul_div_assoc] at hsum
  have hm := (div_le_iff₀ (by positivity : (0:ℝ) < 768^24)).mp hsum
  rw [div_le_div_iff₀ hΩ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (Δ:ℝ)^2)
  change (E.card : ℝ) * _ * _ ≤ _
  linarith only [hm]

end
end V6.Color
