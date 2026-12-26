import V6.FailPairAlt
import V6.FailPairScalar

/-! Specialize the real bounds to the cardinalities of the three
disjoint losses and to the forced colors of the current failure set. -/
namespace V6.FailWalk
open Color Finset Row DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} {D : ℕ} {P : Color V D} {x y w t : V}
    {d g i j η : Fin D} {A I N H K : Finset (Fin D)}
    {Z : Finset V} {W : V → Finset (Fin D)}
    {opened : Fin D → Fin D → Prop}

variable [Fintype V] {r b ω : ℝ}

def Charged (P : Color V D) (x w t : V) (I : Finset (Fin D)) (g d : Fin D)
    (opened : Fin D → Fin D → Prop) :=
  Mandatory P x w t I g d opened ∨ ∃ H K N, Restricted P x w t I H K N g d

theorem fixed_total (ins : I ⊆ P.missing x) (hm : 11 ≤ (I.card:ℝ))
    (test : Weights.PairTests I.card r b ω)
    (ch : Charged P x w t I g d opened) :
    r ≤ total I.card (first P x t I d).card b ω +
      rate I (second P x w t I g d) + b*rate I (third P x w t I g d opened) := by
  have hf : (0:ℝ) ≤ (first P x t I d).card := Nat.cast_nonneg _
  have le : ((first P x t I d).card:ℝ) ≤ I.card :=
    Nat.cast_le.mpr (card_le_card (first_sub _ _ _ _ _))
  rcases ch with pay|⟨H,K,N,h⟩
  · exact compulsory hm test hf le (rate_nonneg hm _) (pay.partner_bound hm)
  have bound := h.partner_bound hm
  rcases h.alternatives ins with sm|few|⟨f7,e10⟩
  · have e : ((pairs P x w t H K N g d).card:ℝ) + 3 ≤ I.card := by exact_mod_cast sm
    refine sparse hm test hf le (rate_nonneg hm _) ?_
    linarith only [e,bound]
  · have f : (I.card:ℝ) ≤ (first P x t I d).card + (6:ℝ) := by exact_mod_cast few
    exact short hm test (by linarith) le (rate_nonneg hm _) (rate_nonneg hm _)
  have f : (I.card:ℝ) = (first P x t I d).card + (7:ℝ) := by exact_mod_cast f7
  have e : ((pairs P x w t H K N g d).card:ℝ) ≤ 10 := by exact_mod_cast e10
  refine five hm test (by linarith) (rate_nonneg hm _) ?_
  linarith only [e,bound]

theorem fixed_total_credit (fl : Fails P x y η true A I Z W)
    (hm : 11 ≤ (I.card:ℝ)) (test : Weights.PairTests I.card r b ω)
    (ch : Charged P x w t I g d opened) :
    r ≤ (1-ω)*((first P x t I d).card/(I.card:ℝ)) +
      rate I (second P x w t I g d) + b*rate I (third P x w t I g d opened) +
      credit I.card (first P x t I d).card b (d ∈ P.forcedSet true A Z W) := by
  have ins : I ⊆ P.missing x := fl.inside ▸ fl.subset
  refine fixed_scalar hm test (Nat.cast_nonneg _) (fun ff => ?_)
    (rate_nonneg hm _) (rate_nonneg hm _) (fixed_total ins hm test ch)
  exact_mod_cast forced_extremes fl ff t

theorem fixed_credit (fl : Fails P x y η true A I Z W)
    (hm : 11 ≤ (I.card:ℝ)) (test : Weights.PairTests I.card r b ω)
    (t : V) (d : Fin D) :
    linkWeight I.card (first P x t I d).card ≤
      credit I.card (first P x t I d).card b (d ∈ P.forcedSet true A Z W) := by
  refine credit_ge_link hm test ?_ (fun ff => ?_)
  · exact_mod_cast (show (first P x t I d).card = 0 ∨ 1 ≤ (first P x t I d).card by omega)
  exact_mod_cast forced_extremes fl ff t

/-- The fixed-deficiency per-test estimate of Section 8, with the actual
interpolated constants of Appendix B. -/
theorem fixed_charge (fl : Fails P x y η true A I Z W)
    (hm : 11 ≤ I.card) (ch : Charged P x w t I g d opened) :
    let M := (I.card:ℝ)
    let f := ((first P x t I d).card:ℝ)
    let s := 1/(M-1)
    Weights.R₀ s ≤ (1-Weights.ω s)*(f/M) +
      rate I (second P x w t I g d) + Weights.B s*rate I (third P x w t I g d opened) +
      credit M f (Weights.B s) (d ∈ P.forcedSet true A Z W) := by
  have mr : 11 ≤ (I.card:ℝ) := by exact_mod_cast hm
  exact fixed_total_credit fl mr (Weights.pair_tests _ mr) ch

end
end V6.FailWalk
