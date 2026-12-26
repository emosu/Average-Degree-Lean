import V6.FailOmitHit

/-! Reindexing by flips at terminals yields the moment bound for Y. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}

def imbalance (P : Color V D) (E : Finset (V × V)) (i j : Fin D) (e : ℝ) : ℝ :=
  (1 - e) * Y P E i j - Y P E j i - 4

def tilt (P : Color V D) (E : Finset (V × V)) (i j : Fin D) (e : ℝ) : ℝ :=
  exp (e / 4 * imbalance P E i j e)

theorem tilt_pos (P : Color V D) (E : Finset (V × V)) (i j : Fin D) (e : ℝ) :
    0 < tilt P E i j e := exp_pos _

private theorem flip_weight (he : 0 ≤ e) (hu : e ≤ 1) (hij : i ≠ j)
    (Q : Space P x y) (E : Finset (V × V)) (t : V) :
    (1 - e) * tilt Q.val E i j e ≤ tilt (flipAt i j t Q).val E i j e := by
  let R := flipAt i j t Q
  have h₁ : Y Q.val E i j ≤ Y R.val E i j + 2 := Y_flip Q E t hij i j (.inr rfl)
  have h₂ : Y R.val E j i ≤ Y Q.val E j i + 2 := by
    have hh := Y_flip (flipAt i j t Q) E t hij j i (Or.inl rfl)
    rw [flip_inv i j t Q] at hh
    exact hh
  have hb : imbalance Q.val E i j e ≤ imbalance R.val E i j e + 4 := by
    unfold imbalance
    linarith only [he, h₂, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu)]
  unfold tilt
  refine le_trans (mul_le_mul_of_nonneg_right
    (show 1 - e ≤ exp (-e) by linarith only [add_one_le_exp (-e)]) (exp_pos _).le) ?_
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hb he]

private theorem local_weight (he : 0 ≤ e) (hu : e ≤ 1) (hij : i ≠ j)
    (Q : Space P x y) (E : Finset (V × V)) :
    ((1 - e) * Y Q.val E i j - 4) * tilt Q.val E i j e ≤
      ∑ t : V, if hit (flipAt i j t Q).val E j i t then
        tilt (flipAt i j t Q).val E i j e else 0 := by
  let W := tilt Q.val E i j e
  let v (t : V) := if hit (flipAt i j t Q).val E j i t then
    tilt (flipAt i j t Q).val E i j e else 0
  have hv (t : V) : 0 ≤ v t := by
    unfold v
    split
    · exact (tilt_pos _ _ _ _ _).le
    · exact le_rfl
  have hw : 0 ≤ W := (tilt_pos _ _ _ _ _).le
  have hlocal (t : V) :
      (if hit Q.val E i j t then (1 - e) * W else 0) ≤ v t +
        (if hit Q.val E i j t ∧ Q.val.touches x y i j t then W else 0) := by
    by_cases hi : hit Q.val E i j t
    · rw [if_pos hi]
      by_cases ht : Q.val.touches x y i j t
      · rw [if_pos ⟨hi, ht⟩]
        linarith only [hv t, mul_nonneg he hw]
      · rw [if_neg (fun h => ht h.2), add_zero]
        unfold v
        rw [if_pos (hit_flip Q ht hi)]
        exact flip_weight he hu hij Q E t
    · simpa [hi] using hv t
  have hsum := sum_le_sum (s := univ) (fun t _ => hlocal t)
  rw [sum_add_distrib, ← sum_filter, ← sum_filter (fun t => hit Q.val E i j t ∧ Q.val.touches x y i j t), ← filter_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hc := mul_le_mul_of_nonneg_right
    (show ((((univ.filter (hit Q.val E i j)).filter (Q.val.touches x y i j)).card : ℝ))
        ≤ 4 by exact_mod_cast hit_exceptional Q.val E x y hij) hw
  change ((1 - e) * Y Q.val E i j - 4) * W ≤ ∑ t : V, v t
  unfold Y
  linarith only [hsum, hc]

private theorem tilt_identity (E : Finset (V × V)) (i j : Fin D) (e : ℝ) :
    (∑ Q : Space P x y, ∑ t : V, if hit (flipAt i j t Q).val E j i t then
        tilt (flipAt i j t Q).val E i j e else 0) =
    ∑ Q : Space P x y, Y Q.val E j i * tilt Q.val E i j e := by
  rw [sum_comm]
  have reindex (t : V) :
      (∑ Q : Space P x y, if hit (flipAt i j t Q).val E j i t then
        tilt (flipAt i j t Q).val E i j e else 0) =
      ∑ Q : Space P x y, if hit Q.val E j i t then tilt Q.val E i j e else 0 :=
    Equiv.sum_comp (flipPerm P x y i j t)
      (fun Q => if hit Q.val E j i t then tilt Q.val E i j e else 0)
  simp_rw [reindex]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, Y]

private theorem imbalance_cost (he : 0 ≤ e) (hu : e ≤ 1) (hij : i ≠ j) (E : Finset (V × V)) :
    (∑ Q : Space P x y, imbalance Q.val E i j e * tilt Q.val E i j e) ≤ 0 := by
  have hs := sum_le_sum fun Q (_ : Q ∈ (univ : Finset (Space P x y))) =>
    local_weight he hu hij Q E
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
set of oriented edges. -/
theorem tilt_bound (he : 0 ≤ e) (hu : e ≤ 1) (E : Finset (V × V)) (i j : Fin D) :
    (∑ Q : Space P x y, tilt Q.val E i j e) ≤ (Fintype.card (Space P x y) : ℝ) := by
  by_cases hij : i = j
  · subst j
    have hi (Q : Space P x y) : tilt Q.val E i i e ≤ 1 := by
      rw [tilt, exp_le_one_iff]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      unfold imbalance
      linarith only [mul_nonneg he (Y_nonneg Q.val E i i)]
    simpa using sum_le_sum (s := univ) (fun Q _ => hi Q)
  have hi (Q : Space P x y) :
      tilt Q.val E i j e ≤ 1 + e / 4 * (imbalance Q.val E i j e * tilt Q.val E i j e) := by
    rw [← mul_assoc]
    exact exp_tangent _
  have hs := sum_le_sum (s := univ) fun Q _ => hi Q
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum] at hs
  exact hs.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (imbalance_cost he hu hij E)))

end
end V6.FailOmit
