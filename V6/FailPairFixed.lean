import V6.FailPairWalk

/-! Combining the three charges of the fixed-deficiency test count before
averaging. All error terms here are explicit functions of the coloring. -/
namespace V6.FailWalk
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t u : V}
    {d i η : Fin D} {A I : Finset (Fin D)}
    {Z S : Finset V} {W : V → Finset (Fin D)}
    {G : Graph V} {R : Fin D → V → Finset (V × V)} {r b ω : ℝ}
open Row DCount
variable {z w : V} {β g j : Fin D} {p : V × V}

theorem fixed_count (crit : G.Critical D) (withinR : within G S R)
    (fail : Fails P x y η true A I Z W) (hm : 11 ≤ I.card) (sz : S.card ≤ D)
    (ok : ∀ d t, ∀ p ∈ R d t, Allowed P x I d t p) :
    let z := S.card/(D:ℝ)
    let T := Loss.C (restrictedRecord P x A I)/(D:ℝ)
    let T_f := (P.forcedSet true A Z W).card/(D:ℝ)
    let T_e := (penultimate P x A I).card/(D:ℝ)
    let M := (I.card:ℝ)
    let s := 1/(M-1)
    let b := Weights.B s
    Weights.R₀ s * (testCount R / (D:ℝ)^3) ≤
      (1-Weights.ω s)*z +
      testSum A R (tableCost P x A I)/(D:ℝ)^3 +
      b*(testSum A R (rowCost P x A I)/(D:ℝ)^3) +
      (z*T + b*(T-T_f) - 2*T_e/M) := by
  intro z T T_f T_e M s b
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((crit.deg_pos x).trans_le (crit.cap x))
  have mp : 11 ≤ (I.card:ℝ) := by exact_mod_cast hm
  have test := Weights.pair_tests _ mp
  have fst := first_total crit withinR P x A I
  have p : (∑ d, ∑ t, ((R d t).card:ℝ)*f₁ P x A I d t)/(D:ℝ)^3 ≤ z := by
    apply (div_le_iff₀ (pow_pos dp 3)).mpr
    refine fst.trans ?_
    calc
      _ ≤ (D:ℝ)*(S.card*(D:ℝ)) := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
      _ = _ := by unfold z; field_simp; ring
  have raw := div_le_div_of_nonneg_right (raw_total fail mp test ok) (pow_pos dp 3).le
  rw [add_div,add_div,add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc] at raw
  exact raw.trans (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left p (sub_nonneg.mpr test.2.2.1)) le_rfl)
    le_rfl) (fixed_sum_credit crit withinR fail hm sz))

end
end V6.FailWalk
