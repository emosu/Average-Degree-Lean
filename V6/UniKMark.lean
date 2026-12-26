import V6.UniKBase

/-! On a mark the walk weight can be bounded by the global weight:
its two-step location puts it in the prescribed support of W. -/
namespace V6.Uni
open Color Graph Graph.Chain Finset DCount LowSquare Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U T : Finset V}
  {x y z : V} {π : V → V → Color V D} {B : Color V D}

open DCount.Initial
variable {e : Fin D}

theorem mark_support (hx : x ∈ U) (hy : y ∈ G.N x) (b : Frame G B x y)
    (hz : z ∈ B.marks x y) : z ∈ G.ball2 U := by
  obtain ⟨a,_,ea⟩ := (mem_filter.mp hz).2
  have yu : y ∈ G.ball1 U := mem_union_right _ (mem_biUnion.mpr ⟨x,hx,hy⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨y,yu,mem_N.mpr (b.edge ea)⟩)

theorem W_mark (hz : z ∈ G.ball2 U) (D : ℕ) :
    29/10 - (2/11)*(G.p D z:ℝ) ≤ W G D U z := by
  rw [W,if_pos hz,Uniform.W]
  refine le_trans ?_ (le_max_left _ _)
  by_cases hu : z ∈ U
  · rw [if_pos hu]
  · rw [if_neg hu,Nat.cast_zero,mul_zero]
    exact sub_le_sub_left (by positivity) _

theorem mark_J (hd : 36 ≤ D) (G : Graph V) (U : Finset V) (z : V) :
    J G D U z ≤ T2 G D (markWeight G D) z := by
  unfold J T2
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine sum_le_sum fun w _ => sum_le_sum fun t _ => ?_
  unfold L
  split
  · exact le_rfl
  · exact (ell_bounds hd (G.p D t)).1

theorem mark_compare (h : G.Critical D) (hd : 36 ≤ D)
    (P : V → ℝ) (hp : ∀ z, P z ≤ 11/12 * J G D U z)
    (hx : x ∈ U) (hy : y ∈ G.N x) (b : Frame G B x y) :
    29/10 - (11/12)*markCost G B x y (markWeight G D) ≤
      markAvg B x y (fun z => W G D U z - P z) := by
  let A (z) := T2 G D (markWeight G D) z + (G.p D z:ℝ)/4
  let k : ℝ := (B.missing x).card
  have kp : 0 < k := by
    unfold k
    rw [root_size h b]
    positivity
  have step (Q : Space B x y) (z) (hz : z ∈ Q.val.marks x y) :
      29/10 - 11/12*A z ≤ W G D U z - P z := by
    have low := W_mark (mark_support hx hy (sample b Q) hz) D
    have upper := (hp z).trans
      (mul_le_mul_of_nonneg_left (mark_J hd G U z) (by norm_num))
    unfold A
    linarith only [low,upper,Nat.cast_nonneg (α := ℝ) (G.p D z)]
  have bound (Q : Space B x y) :
      k * (29/10) - 11/12 * (∑ z ∈ Q.val.marks x y, A z) ≤
        ∑ z ∈ Q.val.marks x y, (W G D U z - P z) := by
    have q := sum_le_sum (step Q)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,marks_card (sample b Q).B,space_A,← mul_sum] at q
    exact q
  have avg := Post.avg_mono bound
  rw [Post.avg_sub,Post.avg_const,Post.avg_mul] at avg
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right avg kp.le)
  change 29/10 - 11/12 * (mean (fun Q : Space B x y => ∑ z ∈ Q.val.marks x y, A z) / k) = _
  rw [sub_div,mul_div_cancel_left₀ _ kp.ne',mul_div_assoc]

theorem mark_average (h : G.Critical D) (hd : 36 ≤ D)
    (P : V → ℝ) (hp : ∀ z, P z ≤ 11/12 * J G D U z)
    (hx : x ∈ U) (hy : y ∈ G.N x) (b : Frame G B x y)
    (he : B.miss y e) (hs : s G D x ≤ 1/3) :
    29/10 - (11/12)*Uniform.JM (G.p D x) (s G D x) (1/(G.p D x:ℝ)) ≤
      markAvg B x y (fun z => W G D U z - P z) :=
  le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (lemma_4_3_marks h hd b he hs) (by norm_num)) _)
    (mark_compare h hd P hp hx hy b)

end
end V6.Uni
