import V6.FDirectRefine

/-! The second estimate for the remaining tests, before averaging over
colorings. The first term is independent of the chosen set of failures. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x y z t : V}
    {a e g d i j c : Fin D} {A O F : Finset (Fin D)}

theorem triples_saving (P : Color V D) (x y : V) (e : Fin D) (n : ℕ)
    (W : V → Finset (Fin D)) (a : V → Fin D) (S : Finset V)
    (hA : ∀ z ∈ S, n ≤ (choices P x (W z) (a z) e).card) (hn : 11 ≤ n) :
    (∑ z ∈ S, ((Initial.triples P x y z (W z) (a z) e).card:ℝ)) ≤
      (S.card:ℝ)*Saving.omega (P.missing x).card n * tableCost P x e +
      (∑ c ∈ P.outside x e, ∑ t,
        Initial.multiplicity P x y e W a S c t * Saving.loss n (N P x c t)) +
      (S.card:ℝ)*(F1 n*(P.missing x).card*((P.outside x e).card:ℝ) +
        F2 n*((P.outside x e).card:ℝ)*((P.outside x e).card-1)) +
      ∑ z ∈ S, lateCost P x z e (choices P x (W z) (a z) e) (P.outside x e) := by
  have point (z) (hz : z ∈ S) :
      ((Initial.triples P x y z (W z) (a z) e).card:ℝ) ≤
        (∑ d ∈ P.outside x e, ∑ g, firstPart P x y z (W z) (a z) e n g d) +
        Saving.omega (P.missing x).card n * tableCost P x e +
        (F1 n*(P.missing x).card*((P.outside x e).card:ℝ) +
          F2 n*((P.outside x e).card:ℝ)*((P.outside x e).card-1)) +
        lateCost P x z e (choices P x (W z) (a z) e) (P.outside x e) := by
    have sub : choices P x (W z) (a z) e ⊆ P.missing x := sdiff_subset
    have hk := (hn.trans (hA z hz)).trans (card_le_card sub)
    exact (triples_refined (y:=y) (z:=z) (hA z hz) hn).trans
      (add_le_add (add_le_add (add_le_add (firstSum_le sub hn e y z (W z) (a z))
        (mul_le_mul_of_nonneg_left (secondSum_le sub (by omega) e)
          (Saving.omega_pos hk hn).le)) le_rfl) le_rfl)
  have s := sum_le_sum point
  simp only [sum_add_distrib] at s
  rw [sum_firstPart] at s
  simp only [sum_const,nsmul_eq_mul] at s
  linarith only [s]

end
end V6.DCount.Dispatch
