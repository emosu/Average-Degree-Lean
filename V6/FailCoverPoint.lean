import V6.FailCoverSmall

/-! Sum over the walks of length two, paying the small-terminal
remainder over a deterministic set of candidate rows. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

namespace Data
variable (q : Data G P x y e fixed R l)

theorem split_ends (z w : V) (a : V → ℝ) :
    (∑ t ∈ q.large z w, a t) + (∑ t ∈ q.small z w, a t) = ∑ t ∈ q.ends z w, a t :=
  sum_filter_add_sum_filter_not _ _ _

theorem row_bound (hd : 64 ≤ D) (lp : ∀ t, 0 ≤ L t)
    (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ))
    (hz : z ∈ q.S) (hk : (q.omitSet z).card ≤ k) (w : V) :
    factor D k * (∑ t ∈ q.ends z w, L t) ≤ q.ntests z w + q.pickedRow L z w +
      fee P x y w (by omega) k := by
  have a := q.large_bound hd lp cap hz hk w
  have b := (mul_le_of_le_one_left (sum_nonneg (s := q.small z w) fun t _ => lp t)
    (factor_le D k)).trans (q.small_bound (by omega) cap hz hk w)
  rw [← q.split_ends z w L,mul_add,ntests,← q.split_ends z w]
  exact (add_le_add a b).trans_eq (by ac_rfl)

def totalFee (G : Graph V) (P : Color V D) (x y : V) (hd : 2 ≤ D) (k : ℕ) :=
  ∑ z ∈ G.N y, ∑ w ∈ G.N z, fee P x y w hd k

theorem point_bound (hd : 64 ≤ D) (lp : ∀ t, 0 ≤ L t)
    (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ))
    (hk : 3 + (if fixed then (P.missing x).card else 0) ≤ k) :
    factor D k * q.mass L ≤
      FailWalk.testCount q.charged + q.pickedCost L + totalFee G P x y (by omega) k := by
  have pre := sum_le_sum fun z hz => sum_le_sum (s := G.N z) fun w _ =>
    q.row_bound hd lp cap hz ((q.omit_size hz).trans hk) w
  simp only [sum_add_distrib,← mul_sum] at pre
  rw [q.count_charged]
  exact pre.trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg q.subset
    fun z _ _ => sum_nonneg fun w _ => fee_pos P x y w _ k))

end Data
end
end V6.FailCover
