import V6.FDirectSplit

/-! Enlarge the sums over available labels only after bounding the
first conversion at the original terminals. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x y z t : V}
    {a e g d i j c : Fin D} {A O F : Finset (Fin D)}

def firstSum (A O : Finset (Fin D)) (w : Fin D → Fin D → ℝ) : ℝ :=
  (∑ c ∈ O, ∑ i ∈ A, w i c) + (∑ g ∈ O, ∑ d ∈ O.erase g, w g d)

def secondSum (P : Color V D) (x : V) (A O : Finset (Fin D)) : ℝ :=
  (∑ g ∈ O, ∑ i ∈ A, single P x g i) + (∑ g ∈ O, ∑ d ∈ O.erase g, double P x g d)

theorem firstSum_le (sub : A ⊆ P.missing x) (hn : 11 ≤ n) (e : Fin D)
    (y z : V) (F : Finset (Fin D)) (a : Fin D) :
    firstSum A (P.outside x e) (firstPart P x y z F a e n) ≤
      ∑ d ∈ P.outside x e, ∑ g, firstPart P x y z F a e n g d := by
  let O := P.outside x e
  let w := firstPart P x y z F a e n
  have rev : (∑ g ∈ O, ∑ d ∈ O.erase g, w g d) = ∑ d ∈ O, ∑ g ∈ O.erase d, w g d := by
    have eq (i) : O.erase i = O.filter (fun j => j ≠ i) := by ext; simp [and_comm]
    simp_rw [eq,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr ne_comm rfl rfl
  have hp : (11:ℝ) ≤ n := by exact_mod_cast hn
  have pos (g d) : 0 ≤ w g d := by
    apply sum_nonneg
    intro t _
    exact le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (by linarith))
  unfold firstSum
  rw [rev,← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  have dis : Disjoint A (O.erase d) :=
    disjoint_left.mpr fun _ hi ho =>
      (mem_filter.mp (mem_erase.mp ho).2).2.1 (mem_missing.mp (sub hi))
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => pos g d

theorem secondSum_le (sub : A ⊆ P.missing x) (hk : 2 ≤ (P.missing x).card)
    (e : Fin D) : secondSum P x A (P.outside x e) ≤ tableCost P x e := by
  have hp : (2:ℝ) ≤ (P.missing x).card := by exact_mod_cast hk
  unfold secondSum tableCost
  dsimp only
  rw [sum_add_distrib]
  apply add_le_add _ le_rfl
  refine sum_le_sum fun g _ => ?_
  simp only [single,← sum_div]
  exact div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _))
    (by linarith)

theorem extra_outer (O : Finset (Fin D)) (b : ℝ) :
    (∑ g ∈ O, ∑ _d ∈ O.erase g, b) = b*(O.card:ℝ)*(O.card-1) := by
  calc
    _ = ∑ _g ∈ O, ((O.card:ℝ)-1)*b := by
      refine sum_congr rfl fun g hg => ?_
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem hg,
        Nat.cast_sub (card_pos.mpr ⟨g,hg⟩ : 1 ≤ O.card),Nat.cast_one]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem extra_mixed (sub : A ⊆ P.missing x) (O : Finset (Fin D)) (hn : 11 ≤ n) :
    (∑ _c ∈ O, ∑ _i ∈ A, F1 n) ≤ F1 n*(P.missing x).card*(O.card:ℝ) := by
  have hp : (11:ℝ) ≤ n := by exact_mod_cast hn
  have pp : 0 < (n:ℝ)-1 := by linarith
  have pq : 0 < (n:ℝ)-3 := by linarith
  have nn : 0 ≤ F1 n := by unfold F1; positivity
  simp only [sum_const,nsmul_eq_mul]
  rw [mul_comm (O.card:ℝ),mul_comm (A.card:ℝ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) nn) (Nat.cast_nonneg _)

end
end V6.DCount.Dispatch
