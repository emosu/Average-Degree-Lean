import V6.FailPairCap
import V6.FailPairWeighted

/-! A₁, weighted inverse multiplicity after one and two changes.
For fixed t and g the edge of color g recovers its incident vertex w. -/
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
open Loss
variable {F : Space P x y → Fin D → V → Finset (V × V)}

variable {n : ℕ}

def tableRun (P : Color V D) (x : V) (I : Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) (d g : Fin D) (i j : I) :=
  ∑ t, if t ∈ Late.lost (P.sweep x i d) x g i j then
    ((witnesses R P d g t).card:ℝ) else 0

theorem tableRun_eq (P : Color V D) (x : V) (A I : Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) :
    testSum A R (tableCost P x A I) =
      ∑ d ∈ Aᶜ, ∑ g ∈ Aᶜ, pairMean (tableRun P x I R d g) := by
  unfold testSum tableCost
  refine sum_congr rfl fun d _ => ?_
  rw [walk_comm]
  refine sum_congr rfl fun g _ => ?_
  have eq (t : V) :
      (∑ p ∈ R d t, if P.edge p.2 t g then rate I (lostTable P x t I g d) else 0) =
      pairMean (fun i j : I => if t ∈ Late.lost (P.sweep x i d) x g i j then
        ((witnesses R P d g t).card:ℝ) else 0) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,lostTable,rate_filter,← pairMean_smul]
    congr 1
    funext i j
    by_cases b : t ∈ Late.lost (P.sweep x i d) x g i j <;> simp [witnesses,b]
  simp_rw [eq]
  exact (pairMean_sum _).symm

theorem unit_sum (U : Finset (Unit × V)) (c : ℝ) (hc : 0 ≤ c) :
    (∑ t, if ((),t) ∈ U then c else 0) ≤ c*(U.card:ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm c]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hc
  exact card_le_card_of_injOn (fun t => ((),t)) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ _ eq => (Prod.mk.inj eq).2)

theorem charge_endpoint {f : V → ℝ} {T : Finset V} {U B : Finset (Unit × V)}
    {u b : ℝ} (up : 0 ≤ u) (bp : 0 ≤ b)
    (known : ∀ t, f t ≤ u ∧ f t ≤ b)
    (cover : ∀ t ∈ T, ((),t) ∈ U ∨ ((),t) ∈ B) :
    (∑ t, if t ∈ T then f t else 0) ≤ u*(U.card:ℝ) + b*(B.card:ℝ) := by
  refine le_trans ?_ (add_le_add (unit_sum U u up) (unit_sum B b bp))
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : t ∈ T
  · rw [if_pos ht]
    rcases cover t ht with h|h
    · rw [if_pos h]
      exact (known t).1.trans (le_add_of_nonneg_right (by split <;> first | exact bp | exact le_rfl))
    rw [if_pos h]
    exact (known t).2.trans (le_add_of_nonneg_left (by split <;> first | exact up | exact le_rfl))
  rw [if_neg ht]
  exact add_nonneg (by split <;> first | exact up | exact le_rfl)
    (by split <;> first | exact bp | exact le_rfl)

end
end V6.FailWalk
