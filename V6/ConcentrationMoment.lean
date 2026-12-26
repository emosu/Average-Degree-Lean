import V6.ConcentrationFlip
import V6.ConcentrationSet
import V6.Loss

/-!
An exponential-moment proof of the concentration lemma. It uses no
independence approximation. For each terminal, the involution of the
previous file reindexes the entire uniform coloring space.
-/
namespace V6.Color
open Finset Real
open scoped Classical
noncomputable section
variable {V : Type} {Δ : ℕ} {P : Color V Δ} {x y : V} {i j : Fin Δ}
  {e : ℝ}

def imbalance (P : Color V Δ) (S : Finset V) (i j : Fin Δ) (e : ℝ) : ℝ :=
  (1 - e) * P.missesOn S i - P.missesOn S j - 4

def tilt (P : Color V Δ) (S : Finset V) (i j : Fin Δ) (e : ℝ) : ℝ :=
  exp (e / 4 * P.imbalance S i j e)

theorem tilt_pos (P : Color V Δ) (S : Finset V) (i j : Fin Δ) (e : ℝ) :
    0 < P.tilt S i j e := exp_pos _

theorem misses_nonneg (P : Color V Δ) (S : Finset V) (i : Fin Δ) :
    0 ≤ P.missesOn S i := Nat.cast_nonneg _

theorem misses_le {S : Finset V} (h : S.card ≤ Δ) (P : Color V Δ) (i : Fin Δ) :
    P.missesOn S i ≤ Δ :=
  Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans h)

variable [Fintype V]

private theorem flip_weight (he : 0 ≤ e) (hu : e ≤ 1) (hij : i ≠ j)
    (Q : Space P x y) (S : Finset V) (t : V) :
    (1 - e) * Q.val.tilt S i j e ≤ (flipAt i j t Q).val.tilt S i j e := by
  let R := flipAt i j t Q
  have h₁ : Q.val.missesOn S i ≤ R.val.missesOn S i + 2 := by
    unfold missesOn
    exact_mod_cast flip_count Q S t hij i (Or.inl rfl)
  have h₂ : R.val.missesOn S j ≤ Q.val.missesOn S j + 2 := by
    have hh := flip_count (flipAt i j t Q) S t hij j (Or.inr rfl)
    rw [flip_inv i j t Q] at hh
    unfold missesOn
    exact_mod_cast hh
  have hb : Q.val.imbalance S i j e ≤ R.val.imbalance S i j e + 4 := by
    unfold imbalance
    linarith only [he, h₂, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu)]
  unfold tilt
  refine le_trans (mul_le_mul_of_nonneg_right
    (show 1 - e ≤ exp (-e) by linarith only [add_one_le_exp (-e)]) (exp_pos _).le) ?_
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hb he]

private theorem local_weight (he : 0 ≤ e) (hu : e ≤ 1) (hij : i ≠ j)
    (Q : Space P x y) (S : Finset V) :
    ((1 - e) * Q.val.missesOn S i - 4) * Q.val.tilt S i j e ≤
      ∑ t ∈ S, if (flipAt i j t Q).val.miss t j then
        (flipAt i j t Q).val.tilt S i j e else 0 := by
  let W := Q.val.tilt S i j e
  let v (t : V) := if (flipAt i j t Q).val.miss t j then
    (flipAt i j t Q).val.tilt S i j e else 0
  have hv (t : V) : 0 ≤ v t := by
    unfold v
    split
    · exact (tilt_pos _ _ _ _ _).le
    · exact le_rfl
  have hw : 0 ≤ W := (tilt_pos _ _ _ _ _).le
  have hlocal (t : V) :
      (if Q.val.miss t i then (1 - e) * W else 0) ≤ v t +
        (if Q.val.miss t i ∧ Q.val.touches x y i j t then W else 0) := by
    by_cases hi : Q.val.miss t i
    · rw [if_pos hi]
      by_cases ht : Q.val.touches x y i j t
      · rw [if_pos ⟨hi, ht⟩]
        linarith only [hv t, mul_nonneg he hw]
      · rw [if_neg (fun h => ht h.2), add_zero]
        unfold v
        rw [if_pos (flip_miss Q ht hi)]
        exact flip_weight he hu hij Q S t
    · simpa [hi] using hv t
  have hsum := sum_le_sum (s := S) (fun t _ => hlocal t)
  rw [sum_add_distrib, ← sum_filter, ← sum_filter (fun t => Q.val.miss t i ∧ Q.val.touches x y i j t), ← filter_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hc := mul_le_mul_of_nonneg_right
    (show ((((S.filter fun v => Q.val.miss v i).filter (Q.val.touches x y i j)).card : ℝ))
        ≤ 4 by exact_mod_cast exceptional_card (P := Q.val) S x y hij) hw
  change ((1 - e) * Q.val.missesOn S i - 4) * W ≤ ∑ t ∈ S, v t
  unfold missesOn
  linarith only [hsum, hc]

private theorem tilt_identity (S : Finset V) (i j : Fin Δ) (e : ℝ) :
    (∑ Q : Space P x y, ∑ t ∈ S, if (flipAt i j t Q).val.miss t j then
        (flipAt i j t Q).val.tilt S i j e else 0) =
    ∑ Q : Space P x y, Q.val.missesOn S j * Q.val.tilt S i j e := by
  rw [sum_comm]
  have reindex (t : V) :
      (∑ Q : Space P x y, if (flipAt i j t Q).val.miss t j then
        (flipAt i j t Q).val.tilt S i j e else 0) =
      ∑ Q : Space P x y, if Q.val.miss t j then Q.val.tilt S i j e else 0 :=
    Equiv.sum_comp (flipPerm P x y i j t)
      (fun Q => if Q.val.miss t j then Q.val.tilt S i j e else 0)
  simp_rw [reindex]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, missesOn]

private theorem imbalance_cost (he : 0 ≤ e) (hu : e ≤ 1) (hij : i ≠ j) (S : Finset V) :
    (∑ Q : Space P x y, Q.val.imbalance S i j e * Q.val.tilt S i j e) ≤ 0 := by
  have hs := sum_le_sum fun Q (_ : Q ∈ (univ : Finset (Space P x y))) =>
    local_weight he hu hij Q S
  rw [tilt_identity] at hs
  refine le_trans (le_of_eq ?_) (sub_nonpos.mpr hs)
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun Q _ => ?_
  unfold imbalance
  ring

private theorem exp_tangent (u : ℝ) : exp u ≤ 1 + u * exp u := by
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
  rw [← exp_add, neg_add_cancel, exp_zero] at hh
  linarith only [hh]

/-- The mean exponential weight is at most one for every deterministic
set of tested vertices. -/
theorem tilt_bound (he : 0 ≤ e) (hu : e ≤ 1) (S : Finset V) (i j : Fin Δ) :
    (∑ Q : Space P x y, Q.val.tilt S i j e) ≤ (Fintype.card (Space P x y) : ℝ) := by
  by_cases hij : i = j
  · subst j
    have hi (Q : Space P x y) : Q.val.tilt S i i e ≤ 1 := by
      rw [tilt, exp_le_one_iff]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      unfold imbalance
      linarith only [mul_nonneg he (misses_nonneg Q.val S i)]
    simpa using sum_le_sum (s := univ) (fun Q _ => hi Q)
  have hi (Q : Space P x y) :
      Q.val.tilt S i j e ≤ 1 + e / 4 * (Q.val.imbalance S i j e * Q.val.tilt S i j e) := by
    rw [← mul_assoc]
    exact exp_tangent _
  have hs := sum_le_sum (s := univ) fun Q _ => hi Q
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum] at hs
  exact hs.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (imbalance_cost he hu hij S)))

end
end V6.Color
