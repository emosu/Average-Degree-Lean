import V6.FDirectEscapeBound
import V6.InitialSaving

/-! The first conversion is charged at the actual terminals of the
original tests. An average over any admissible sublist is bounded by
the protected path multiplicity, truncated at one. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x y z t : V}
    {a e g d i j c : Fin D} {A O F : Finset (Fin D)}

theorem first_sum (U : Finset V) (sub : A ⊆ P.missing x) (hA : n-1 ≤ A.card)
    (hn : 11 ≤ n) (d : Fin D) :
    (∑ i ∈ A, ((U ∩ Direct.hit P x d i).card:ℝ))/(A.card:ℝ) ≤
      ∑ t ∈ U, Saving.loss n (N P x d t) := by
  have ct (i) : ((U ∩ Direct.hit P x d i).card:ℝ) =
      ∑ t ∈ U, if P.record x i d = some t then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have e : U ∩ Direct.hit P x d i = U.filter (fun t => P.record x i d = some t) := by
      ext; simp [Direct.hit]
    rw [e]
  have p : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have q : (11:ℝ) ≤ n := by exact_mod_cast hn
  have r := Nat.cast_le (α:=ℝ) |>.mpr hA
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at r
  simp_rw [ct]
  rw [sum_comm,sum_div]
  apply sum_le_sum
  intro t _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Saving.loss]
  apply le_min
  · exact (div_le_one p).mpr (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  · apply div_le_div₀ (Nat.cast_nonneg _) _ (by linarith) r
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))

def firstPart (P : Color V D) (x y z : V) (F : Finset (Fin D))
    (a e : Fin D) (n : ℕ) (g d : Fin D) : ℝ :=
  ∑ t ∈ targets P x y z F a e g d, Saving.loss n (N P x d t)

theorem sum_firstPart (P : Color V D) (x y : V) (e : Fin D) (n : ℕ)
    (W : V → Finset (Fin D)) (a : V → Fin D) (S : Finset V) :
    (∑ z ∈ S, ∑ d ∈ P.outside x e, ∑ g, firstPart P x y z (W z) (a z) e n g d) =
    ∑ d ∈ P.outside x e, ∑ t, Initial.multiplicity P x y e W a S d t * Saving.loss n (N P x d t) := by
  have eq (z : V) (d : Fin D) :
      (∑ g, firstPart P x y z (W z) (a z) e n g d) =
      ∑ t, ((Initial.hits P x y e W a z t d).card:ℝ) * Saving.loss n (N P x d t) := by
    have term (g : Fin D) : firstPart P x y z (W z) (a z) e n g d =
        ∑ t, if (t,g,d) ∈ Initial.triples P x y z (W z) (a z) e then
          Saving.loss n (N P x d t) else 0 := by
      rw [← sum_filter,firstPart]
      refine sum_congr ?_ fun _ _ => rfl
      ext t; simp only [mem_filter,mem_univ,true_and,mem_targets]
    simp_rw [term]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by rw [← sum_filter,sum_const,nsmul_eq_mul,Initial.hits]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by rw [Initial.multiplicity,sum_mul]

end
end V6.DCount.Dispatch
