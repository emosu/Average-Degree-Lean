import V6.FailCover

/-! Reserve every selected edge for the separate restoration count by
removing all its labels from the preliminary test index. -/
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

def preLabels (z w t : V) := if t ∈ q.pickedEnds z w then ∅ else q.labels z w t

def preTests (d : Fin D) (t : V) : Finset (V × V) :=
  univ.filter fun p => p.1 ∈ q.S ∧ p.2 ∈ G.N p.1 ∧ t ∈ q.ends p.1 p.2 ∧
    d ∈ q.preLabels p.1 p.2 t

theorem mem_pre :
    p ∈ q.preTests d t ↔ p ∈ q.charged d t ∧ t ∉ q.pickedEnds p.1 p.2 := by
  by_cases h : t ∈ q.pickedEnds p.1 p.2 <;> simp [preTests,preLabels,h,charged]

theorem pre_subset (d : Fin D) (t : V) : q.preTests d t ⊆ q.charged d t :=
  fun _ hp => (q.mem_pre.mp hp).1

theorem within_pre : FailWalk.within G q.S q.preTests :=
  fun d t p hp => q.within d t p (q.pre_subset d t hp)

theorem unbounded_pre (q : Data G P x y e false R l) :
    ∀ d t, ∀ p ∈ q.preTests d t, FailDraw.Allowed P x y e l d t p :=
  fun d t p hp => q.unbounded_allowed d t p (q.pre_subset d t hp)

def preCount (z w : V) := ∑ t ∈ q.ends z w, ((q.preLabels z w t).card:ℝ)

theorem count_preTests :
    FailWalk.testCount q.preTests = ∑ z ∈ q.S, ∑ w ∈ G.N z, q.preCount z w := by
  let cost (d : Fin D) (t : V) (p : V × V) := if p.1 ∈ q.S ∧ p.2 ∈ G.N p.1 ∧
    t ∈ q.ends p.1 p.2 ∧ d ∈ q.preLabels p.1 p.2 t then (1:ℝ) else 0
  have h1 (d t) : ((q.preTests d t).card:ℝ) = ∑ p, cost d t p := by
    unfold cost preTests
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h2 (p : V × V) (t) : (∑ d, cost d t p) =
      if p.1 ∈ q.S ∧ p.2 ∈ G.N p.1 ∧ t ∈ q.ends p.1 p.2
      then ((q.preLabels p.1 p.2 t).card:ℝ) else 0 := by
    unfold cost
    by_cases hz : p.1 ∈ q.S
    · by_cases hw : p.2 ∈ G.N p.1
      · by_cases ht : t ∈ q.ends p.1 p.2
        · simp only [hz,hw,ht,true_and,if_true]
          rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
        simp [ht]
      simp [hw]
    simp [hz]
  have h3 (t) : (∑ d, ∑ p, cost d t p) = ∑ p, ∑ d, cost d t p := sum_comm
  have h4 (s : Finset V) (a : V → ℝ) :
      (∑ v ∈ s, a v) = ∑ v, if v ∈ s then a v else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  unfold FailWalk.testCount
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [h3,h2]
  rw [sum_comm,Fintype.sum_prod_type,h4 q.S]
  refine sum_congr rfl fun z _ => ?_
  rw [h4 (G.N z)]
  by_cases hz : z ∈ q.S
  · simp only [hz,true_and,if_true]
    apply sum_congr rfl
    intro w _
    by_cases hw : w ∈ G.N z
    · simp only [hw,true_and,if_true]
      exact (h4 _ _).symm
    simp [hw]
  simp [hz]

theorem large_pre (hd : 64 ≤ D) (lp : ∀ t, 0 ≤ L t)
    (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ))
    (hz : z ∈ q.S) (hk : (q.omitSet z).card ≤ k) (w : V) :
    factor D k * (∑ t ∈ q.large z w, L t) ≤
      (∑ t ∈ q.large z w, ((q.preLabels z w t).card:ℝ)) + q.pickedRow L z w := by
  rw [mul_sum,pickedRow,pickedEnds,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  split
  · exact (mul_le_of_le_one_left (lp t) (factor_le D k)).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · next ng =>
      have no : t ∉ q.pickedEnds z w := fun a => ng (mem_filter.mp a).2
      rw [add_zero,preLabels,if_neg no]
      refine factor_weight (lp t) ((cap t).trans (Nat.cast_le.mpr (Nat.sub_le _ 1)))
        (Nat.cast_nonneg _) (mem_filter.mp ht).2 hd ?_
      have cnt := (Joint.deficit q.frame t).trans (q.large_size hz ht ng)
      exact_mod_cast (show G.p D t ≤ (q.labels z w t).card+k+10 by omega)

theorem row_pre (hd : 64 ≤ D) (lp : ∀ t, 0 ≤ L t)
    (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ))
    (hz : z ∈ q.S) (hk : (q.omitSet z).card ≤ k) (w : V) :
    factor D k * (∑ t ∈ q.ends z w, L t) ≤ q.preCount z w + q.pickedRow L z w +
      fee P x y w (by omega) k := by
  have a := q.large_pre hd lp cap hz hk w
  have b := (mul_le_of_le_one_left (sum_nonneg (s := q.small z w) fun t _ => lp t)
    (factor_le D k)).trans (q.small_bound (by omega) cap hz hk w)
  rw [← q.split_ends z w L,mul_add,preCount,← q.split_ends z w]
  have eq : (∑ t ∈ q.small z w, ((q.labels z w t).card:ℝ)) =
      ∑ t ∈ q.small z w, ((q.preLabels z w t).card:ℝ) := by
    apply sum_congr rfl
    intro t ht
    have n : t ∉ q.pickedEnds z w := fun m =>
      (mem_filter.mp ht).2 (mem_filter.mp (mem_filter.mp m).1).2
    rw [preLabels,if_neg n]
  rw [eq] at b
  exact (add_le_add a b).trans_eq (by ac_rfl)

theorem point_pre (hd : 64 ≤ D) (lp : ∀ t, 0 ≤ L t)
    (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ))
    (hk : 3 + (if fixed then (P.missing x).card else 0) ≤ k) :
    factor D k * q.mass L ≤
      FailWalk.testCount q.preTests + q.pickedCost L + totalFee G P x y (by omega) k := by
  have pre := sum_le_sum fun z hz => sum_le_sum (s := G.N z) fun w _ =>
    q.row_pre hd lp cap hz ((q.omit_size hz).trans hk) w
  simp only [sum_add_distrib,← mul_sum] at pre
  rw [q.count_preTests]
  exact pre.trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg q.subset
    fun z _ _ => sum_nonneg fun w _ => fee_pos P x y w _ k))

end Data

theorem mean_coverage_pre (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (q : ∀ Q : Space P x y, Data G Q.val x y e fixed R l)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ ((G.p D t-1:ℕ):ℝ))
    (hk : 3 + (if fixed then (P.missing x).card else 0) ≤ k) :
    (1-((k:ℝ)+10)/(log D)^2)*mean (fun Q => (q Q).mass L) ≤
      mean (fun Q => FailWalk.testCount (q Q).preTests) +
      mean (fun Q => (q Q).pickedCost L) +
      (D:ℝ)^2*(smallPrice D k (99*(log D)^2) + (log D)^2) := by
  have size (Q : Space P x y) : 3 + (if fixed then (Q.val.missing x).card else 0) ≤ k := by
    rw [DCount.space_A]
    exact hk
  have pre := div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) fun Q _ => (q Q).point_pre hd lp cap (size Q))
    (Nat.cast_nonneg (Fintype.card (Space P x y)))
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,mul_div_assoc,add_div,add_div] at pre
  exact pre.trans (add_le_add le_rfl (totalFee_mean h f (by omega) k))

end
end V6.FailCover
