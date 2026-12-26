import V6.InitialMultiplicity
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {l : V → ℝ} {B : ℝ}
open Row Row.Retain
variable {β : Fin D} {U : Finset (Fin D)}

variable {S : Finset V} {d₀ : ℝ} {k n : ℕ}
open Saving

theorem first_actual (size : (P.missing x).card = k) (hj : j=1 ∨ j=2)
    (eq : k=n+j) (hn : 17 ≤ n) (y : V) (e : Fin D) (S : Finset V)
    (hD : 36 ≤ D) (hd : 0 < d₀) (hs : (S.card:ℝ) ≤ d₀ * D)
    (W : V → Finset (Fin D)) (A : V → Fin D) :
    (∑ c ∈ P.outside x e, ∑ t, multiplicity P x y e W A S c t * loss n (DCount.N P x c t)) /
        (d₀ * (D:ℝ)^3) ≤
      sigma n * (∑ z ∈ S, ((triples P x y z (W z) (A z) e).card:ℝ)) / (d₀ * (D:ℝ)^3) +
      2*omega k n*f D*Saving.B P x e k - f D*(Saving.R P x e S n).card / D := by
  have hh : (12:ℝ) ≤ D := by exact_mod_cast (by omega : 12 ≤ D)
  have hi (c : Fin D) (_ : c ∈ P.outside x e) (t : V) :
      multiplicity P x y e W A S c t ≤ d₀ * D * ((D:ℝ)-12) := by
    refine (sum_le_card_nsmul S _ ((D:ℝ)-12) ?_).trans ?_
    · intro z _
      have hb := Nat.cast_le (α := ℝ) |>.mpr (hits_bound P x y e W A z t c)
      rwa [Nat.cast_sub (by omega : 12 ≤ D),Nat.cast_ofNat] at hb
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hh)
  have lo (c : Fin D) (_ : c ∈ P.outside x e) (t : V) :
      0 ≤ multiplicity P x y e W A S c t := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have sg : 0 ≤ sigma n := by unfold sigma; positivity
  exact (first_loss size hj eq hn e S hD hd _ lo hi).trans
    (sub_le_sub (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_multiplicity P x y e W A S) sg) (by positivity)) le_rfl) le_rfl)

end
end V6.DCount.Initial
