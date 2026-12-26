import V6.FailCoverPicks

/-! At large ends, charge the selected edges at full weight and account
for all other exclusions by reducing the coefficient on the left. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

def factor (D k : ℕ) : ℝ := 1-((k:ℝ)+10)/(log D)^2

theorem factor_le (D k : ℕ) : factor D k ≤ 1 :=
  sub_le_self _ (div_nonneg (by positivity) (sq_nonneg _))

theorem factor_weight {p n a : ℝ} (pa : 0 ≤ a) (cap : a ≤ p) (pn : 0 ≤ n)
    (lg : (log D)^2 < p) (hd : 64 ≤ D) (ub : p ≤ n + k + 10) :
    factor D k * a ≤ n := by
  by_cases pos : 0 ≤ factor D k
  · refine (mul_le_mul_of_nonneg_left cap pos).trans ?_
    have lp := zero_lt_one.trans (log_sq_one hd)
    have le := mul_le_mul_of_nonneg_left lg.le (show 0 ≤ ((k:ℝ)+10)/(log D)^2 by positivity)
    rw [div_mul_cancel₀ _ lp.ne'] at le
    unfold factor
    linarith only [ub,le]
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) pa).trans pn

namespace Data
variable (q : Data G P x y e fixed R l)

omit [Fintype V] in
theorem direct_size (init : w = x ∨ w = y ∨ t = y) :
    (P.missing t).card ≤ (q.labels z w t).card + (P.missing t ∩ q.omitSet z).card := by
  rw [labels,if_pos init,card_sdiff_add_card_inter]

theorem large_size (hz : z ∈ q.S) (ht : t ∈ q.large z w)
    (ng : edgeLabel P w t e ∉ q.picks z w) :
    (P.missing t).card ≤ (q.labels z w t).card + (q.omitSet z).card + 10 := by
  by_cases special : w = x ∨ w = y ∨ t = y
  · exact (q.direct_size special).trans ((Nat.add_le_add_left
      (card_le_card inter_subset_right) _).trans (Nat.le_add_right _ _))
  have hc := special
  simp only [not_or] at hc
  have fresh := (mem_filter.mp ht).1
  have s := q.base hz (Ne.symm hc.1) (Ne.symm hc.2.1) fresh
  rw [labels,if_neg special]
  exact (q.selection s).cover s (mem_erase.mpr ⟨hc.2.2,ht⟩)
    (live_terminal fresh (Ne.symm hc.2.2)) ng

theorem large_bound (hd : 64 ≤ D) (lp : ∀ t, 0 ≤ L t)
    (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ))
    (hz : z ∈ q.S) (hk : (q.omitSet z).card ≤ k) (w : V) :
    factor D k * (∑ t ∈ q.large z w, L t) ≤
      (∑ t ∈ q.large z w, ((q.labels z w t).card:ℝ)) + q.pickedRow L z w := by
  rw [mul_sum,pickedRow,pickedEnds,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  split
  · exact (mul_le_of_le_one_left (lp t) (factor_le D k)).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · next ng =>
      rw [add_zero]
      refine factor_weight (lp t) ((cap t).trans (Nat.cast_le.mpr (Nat.sub_le _ 1)))
        (Nat.cast_nonneg _) (mem_filter.mp ht).2 hd ?_
      have cnt := (Joint.deficit q.frame t).trans (q.large_size hz ht ng)
      exact_mod_cast (show G.p D t ≤ (q.labels z w t).card+k+10 by omega)

end Data
end
end V6.FailCover
