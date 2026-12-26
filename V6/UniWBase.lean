import V6.UniBase

/-! The mass reaching each failure is averaged over the colorings of
its own blank. Reversing the original two-edge walks bounds any
nonnegatively weighted sum of these masses. -/
namespace V6.Uni
open Color Graph Graph.Chain Finset DCount DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z t w : V}

namespace Failure

def prob (r : Data G D) (x y z : V) :=
  Loss.mean (fun R : Space (r.π x y) x y =>
    if z ∈ Z R.val x y (r.η x y) then (1:ℝ) else 0)

def mass (r : Data G D) (x z : V) :=
  Uniform.ell D (G.p D x) / (D:ℝ)^2 * ∑ y ∈ G.N x, prob r x y z

def total (r : Data G D) (U : Finset V) (z : V) :=
  ∑ x ∈ roots G D U, Uniform.v (s G D x) * mass r x z

theorem prob_nn (r : Data G D) (x y z : V) : 0 ≤ prob r x y z := by
  unfold prob Loss.mean
  refine div_nonneg (sum_nonneg fun _ _ => ?_) (Nat.cast_nonneg _)
  split <;> norm_num

theorem mass_nn (hd : 36 ≤ D) (r : Data G D) (x z : V) : 0 ≤ mass r x z :=
  mul_nonneg (div_nonneg (ell_bounds hd _).1 (sq_nonneg _))
    (sum_nonneg fun _ _ => prob_nn r _ _ _)

theorem neighbor (r : Data G D) (hy : y ∈ G.N x) (R : Space (r.π x y) x y)
    (hz : z ∈ Z R.val x y (r.η x y)) : z ∈ G.N y := by
  obtain ⟨_,a,ea,_⟩ := (mem_filter.mp hz).2
  exact mem_N.mpr (((LowSquare.sample (r.frame _ _ hy) R).E _ _).mp (.inl ⟨a,ea⟩))

theorem prob_le (r : Data G D) (hy : y ∈ G.N x) (z : V) :
    prob r x y z ≤ if y ∈ G.N z then (1:ℝ) else 0 := by
  refine (Post.avg_mono (f := fun R : Space (r.π x y) x y =>
    if z ∈ Z R.val x y (r.η x y) then (1:ℝ) else 0)
    (g := fun _ => if y ∈ G.N z then (1:ℝ) else 0) ?_).trans_eq (Post.avg_const _)
  intro R
  dsimp only
  by_cases hz : z ∈ Z R.val x y (r.η x y)
  · rw [if_pos hz,if_pos (mem_N.mpr (G.symm (mem_N.mp (neighbor r hy R hz))))]
  · rw [if_neg hz]
    split <;> norm_num

theorem reverse_count (r : Data G D) (x z : V) :
    (∑ y ∈ G.N x, prob r x y z) ≤ ∑ y ∈ G.N z, if x ∈ G.N y then (1:ℝ) else 0 := by
  refine (sum_le_sum (s := G.N x) fun _ hy => prob_le r hy z).trans_eq ?_
  rw [← sum_filter,← sum_filter]
  have eq : (G.N x).filter (fun y => y ∈ G.N z) =
      (G.N z).filter (fun y => x ∈ G.N y) := by
    ext y
    simp only [mem_filter,mem_N]
    exact ⟨fun p => ⟨p.2,G.symm p.1⟩,fun p => ⟨G.symm p.2,p.1⟩⟩
  rw [eq]

theorem weighted (hd : 36 ≤ D) (r : Data G D) (U : Finset V)
    (w b : V → ℝ) (nn : ∀ t ∈ roots G D U, 0 ≤ w t) (bn : ∀ t, 0 ≤ b t)
    (cap : ∀ t ∈ roots G D U, w t * Uniform.ell D (G.p D t) ≤ b t) (z : V) :
    (∑ x ∈ roots G D U, w x * mass r x z) ≤ T2 G D b z := by
  have point (x) (hx : x ∈ roots G D U) :
      w x * mass r x z ≤ (∑ y ∈ G.N z, if x ∈ G.N y then b x else 0)/(D:ℝ)^2 := by
    have _pos := mul_nonneg (nn x hx) (ell_bounds hd (G.p D x)).1
    have bm := mul_le_mul (cap x hx) (reverse_count r x z)
      (sum_nonneg fun _ _ => prob_nn r _ _ _) (bn x)
    conv_rhs at bm => rw [mul_sum]
    simp only [mul_ite,mul_one,mul_zero] at bm
    unfold mass
    rw [← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right bm (sq_nonneg _)
  refine (sum_le_sum point).trans ?_
  rw [T2,← sum_div,sum_comm]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine sum_le_sum fun y _ => ?_
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun _ hx => (mem_filter.mp hx).2
  · exact fun x _ _ => bn x

theorem v_bounds (h : G.Critical D) (hd : 36 ≤ D) (hx : 12 ≤ G.p D x) :
    0 < Uniform.v (s G D x) ∧ Uniform.v (s G D x) ≤ 11/12 := by
  obtain ⟨_,_,hp,hb,_⟩ := ((h.lemma_4_4 hd).2 x).1 hx
  exact ⟨hp,hb⟩

theorem total_le (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D) (U : Finset V) (z : V) :
    total r U z ≤ 11/12 * J G D U z := by
  have b : (∑ x ∈ roots G D U, 1 * mass r x z) ≤ J G D U z := by
    refine weighted hd r U (fun _ => 1) (L G D U) (fun _ _ => zero_le_one) ?_ ?_ z
    · intro t
      unfold L
      split
      · exact (ell_bounds hd _).1
      · exact le_rfl
    · intro t ht
      rw [one_mul,L,if_pos (mem_filter.mp ht).1]
  simp only [one_mul] at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 11/12))
  rw [mul_sum]
  exact sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_right (v_bounds h hd (mem_filter.mp hx).2).2 (mass_nn hd r x z)

theorem square (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D) (U : Finset V) (z : V) :
    (total r U z)^2 ≤ ∑ x ∈ roots G D U,
      Uniform.v (s G D x)^2 * mass r x z * T2 G D (failureWeight G D x) z := by
  have b := mixed (roots G D U) (fun x => Uniform.v (s G D x)) (fun x => mass r x z)
    (fun x t => Uniform.pair (s G D x) (s G D t))
    (fun _ hx => (v_bounds h hd (mem_filter.mp hx).2).1)
    (fun _ _ => mass_nn hd r _ _) (fun _ _ _ _ => le_rfl)
  refine b.trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (sq_nonneg _) (mass_nn hd r x z)))
  exact weighted hd r U (fun t => Uniform.pair (s G D x) (s G D t)) (failureWeight G D x)
    (fun _ _ => (pair_bounds _ _).1)
    (fun _ => mul_nonneg (pair_bounds _ _).1 (ell_bounds hd _).1) (fun _ _ => le_rfl) z

end Failure
end
end V6.Uni