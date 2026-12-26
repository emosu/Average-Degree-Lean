import V6.FailPairCorrection

/-! The total per-color credit paid on any set of charged walks in one
coloring. The two multiplicity bounds are applied separately to the
linked mass and the remaining nonnegative correction. -/
namespace V6.FailWalk
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t u : V}
    {d i η : Fin D} {A I : Finset (Fin D)}
    {Z S : Finset V} {W : V → Finset (Fin D)}
    {G : Graph V} {R : Fin D → V → Finset (V × V)} {r b ω : ℝ}

def creditBill (P : Color V D) (x : V) (A I : Finset (Fin D))
    (Z : Finset V) (W : V → Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) (b : ℝ) :=
  ∑ d, ∑ t, ((R d t).card:ℝ) *
    credit I.card (first P x t I d).card b (d ∈ P.forcedSet true A Z W)

theorem credit_total (crit : G.Critical D) (ok : within G S R)
    (fail : Fails P x y η true A I Z W) (hm : 11 ≤ I.card) (sz : S.card ≤ D)
    (test : Weights.PairTests I.card r b ω) :
    creditBill P x A I Z W R b ≤
      ((S.card:ℝ)*D)*Loss.C (restrictedRecord P x A I) +
      (D:ℝ)^2*(b*(Loss.C (restrictedRecord P x A I) - (P.forcedSet true A Z W).card) -
        2/(I.card:ℝ)*(penultimate P x A I).card) := by
  have link : Loss.C (restrictedRecord P x A I) =
      ∑ d, ∑ t, linkWeight I.card (first P x t I d).card := by
    rw [Loss.C_sum]
    simp_rw [first_linked fail.subset fail.inside hm]
  rw [← correction_sum fail hm,link,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have bound := test_cap crit ok d t
  have bound' : ((R d t).card:ℝ) ≤ (D:ℝ)^2 := by
    rw [sq]
    exact bound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz) (Nat.cast_nonneg _))
  have le := fixed_credit fail (by exact_mod_cast hm) test t d
  linarith only [mul_le_mul_of_nonneg_right bound
    (linkWeight_nonneg hm (first P x t I d).card),
    mul_le_mul_of_nonneg_right bound' (sub_nonneg.mpr le)]

/-- Fixed deficiency, the displayed simultaneous saving of Section 8
before averaging over the coloring. -/
theorem fixed_sum_credit (crit : G.Critical D) (ok : within G S R)
    (fail : Fails P x y η true A I Z W) (hm : 11 ≤ I.card) (sz : S.card ≤ D) :
    let z := S.card/(D:ℝ)
    let T := Loss.C (restrictedRecord P x A I)/(D:ℝ)
    let T_f := (P.forcedSet true A Z W).card/(D:ℝ)
    let T_e := (penultimate P x A I).card/(D:ℝ)
    let M := (I.card:ℝ)
    let b := Weights.B (1/(M-1))
    creditBill P x A I Z W R b / (D:ℝ)^3 ≤ z*T + b*(T-T_f) - 2*T_e/M := by
  intro z T T_f T_e M b
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((crit.deg_pos x).trans_le (crit.cap x))
  have mp : 11 ≤ (I.card:ℝ) := by exact_mod_cast hm
  have mi : 0 < (I.card:ℝ) := by linarith
  apply (div_le_iff₀ (pow_pos dp 3)).mpr
  refine (credit_total crit ok fail hm sz (Weights.pair_tests _ mp)).trans_eq ?_
  dsimp only [z,T,T_f,T_e,b,M]
  field_simp
  ring

end
end V6.FailWalk
