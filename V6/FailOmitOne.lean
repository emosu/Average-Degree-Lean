import V6.FailOmitWalk

/-! A single exceptional event controls every color chosen at a given
failure, even when the colors are chosen after observing the coloring. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}

theorem one_crude (h : G.Critical D) (P : Color V D) (u : V) (i : Fin D) :
    one G P u i ≤ (D:ℝ)^2 := by
  unfold one
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap u)) (Nat.cast_nonneg _))
  rw [Graph.deg,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun w _ => Joint.row_edge_le P w i _ _
    (Nat.cast_nonneg _) (fun t _ => Nat.cast_le.mpr (by unfold Graph.p; omega))

theorem one_good (h : G.Critical D) (f : Frame G P x y) (Q : Space P x y)
    (ok : Q ∉ outliers P x y (big G D u)) (i : Fin D) :
    one G Q.val u i ≤ ((big G D u).card:ℝ) + D*(D:ℝ)^(2/3:ℝ) + D*(log D)^2 := by
  have small : (∑ p ∈ walks G u, if Q.val.edge p.1 p.2 i then (log D)^2 else 0)
      ≤ D*(log D)^2 := by
    rw [walks_sum G u (fun w t => if Q.val.edge w t i then (log D)^2 else 0)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap u)) (sq_nonneg _))
    rw [Graph.deg,← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun w _ => Joint.row_edge_le Q.val w i _ _
      (sq_nonneg _) (fun t _ => le_rfl)
  refine le_trans ?_ (add_le_add (large_bound f Q ok i) small)
  rw [one,← walks_sum G u (fun w t => if Q.val.edge w t i then (G.p D t:ℝ) else 0),
    big,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases ev : Q.val.edge p.1 p.2 i
  · simp only [ev,if_true]
    split
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · next ht => simpa using le_of_not_gt ht
  · simp [ev]

def penalty (G : Graph V) (P : Color V D) (x y : V) (Q : Space P x y) (u : V) : ℝ :=
  D*(D:ℝ)^(2/3:ℝ) + D*(log D)^2 +
  if Q ∈ outliers P x y (big G D u) then (D:ℝ)^2 else 0

theorem penalty_nonneg (G : Graph V) (Q : Space P x y) (u : V) :
    0 ≤ penalty G P x y Q u := by
  unfold penalty
  exact add_nonneg (by positivity) (ite_nonneg (sq_nonneg _) le_rfl)

theorem penalty_mean (h : G.Critical D) (P : Color V D) (x y u : V) (hd : 64 ≤ D) :
    mean (fun Q => penalty G P x y Q u) ≤
      D*(D:ℝ)^(2/3:ℝ) + D*(log D)^2 + (D:ℝ)^2*(768^24/(D:ℝ)^6) := by
  have hp : (0:ℝ) < Fintype.card (Space P x y) := by exact_mod_cast Fintype.card_pos
  unfold penalty mean
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hp.ne',
    mul_comm _ ((D:ℝ)^2),mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Y_tail P x y (big_sources h u) hd) (sq_nonneg _))

theorem one_adaptive (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (L : V → ℝ) (lp : ∀ t, 0 ≤ L t)
    (lg : ∀ t, (log D)^2 < (G.p D t:ℝ) → (log D)^2-1 ≤ L t)
    (Q : Space P x y) (u : V) (i : Fin D) :
    one G Q.val u i ≤ (D:ℝ)^2/((log D)^2-1) * DCount.T2 G D L u + penalty G P x y Q u := by
  refine le_trans ?_ (add_le_add (big_cap hd L lp lg u) le_rfl)
  unfold penalty
  split
  · exact (one_crude h Q.val u i).trans (le_trans
      (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  · next ok =>
      rw [add_zero,← add_assoc]
      exact one_good h f Q ok i

end
end V6.FailOmit
