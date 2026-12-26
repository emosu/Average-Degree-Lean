import V6.UniWBase

/-! The contribution of one blank. The destination rate may vary with
the neighbor, so no averaging of q inside a nonlinear expression is used. -/
namespace V6.Uni
open Color Graph Graph.Chain Finset DCount DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z t w : V}

namespace Failure

def score (G : Graph V) (D : ℕ) (U : Finset V) (x z : V) :=
  let v := Uniform.v (s G D x)
  2*v*W G D U z - v^2*T2 G D (failureWeight G D x) z

def reward (r : Data G D) (x y : V) :=
  let m := G.p D x
  let a := s G D x
  Uniform.Q m a (1/(m:ℝ)) (q r x y) (Uniform.cap a) (Uniform.T₂ (m-1))

theorem W_lower (r : Data G D) (hx : x ∈ U) (hy : y ∈ G.N x)
    (R : Space (r.π x y) x y) (hz : z ∈ Z R.val x y (r.η x y)) :
    29/10 - (2/11)*(G.p D z:ℝ) ≤ W G D U z := by
  have ym : y ∈ G.ball1 U := mem_union_right _ (mem_biUnion.mpr ⟨x,hx,hy⟩)
  have zm : z ∈ G.ball2 U := mem_union_right _
    (mem_biUnion.mpr ⟨y,ym,neighbor r hy R hz⟩)
  rw [W,if_pos zm]
  refine le_trans ?_ (le_max_left _ _)
  by_cases h : z ∈ U
  · rw [if_pos h]
  · rw [if_neg h,Nat.cast_zero]
    linarith [Nat.cast_nonneg (α := ℝ) (G.p D z)]

theorem score_avg (r : Data G D) (x y : V) (f : V → ℝ) :
    (∑ z, f z * prob r x y z) =
      Loss.mean (fun R : Space (r.π x y) x y => ∑ z ∈ Z R.val x y (r.η x y), f z) := by
  unfold prob Loss.mean
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun R _ => ?_
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  congr 1
  ext z
  simp

private theorem compare {v p M w : ℝ} (vp : 0 < v) (b : 29/10 - (2/11)*p ≤ w) :
    2*v*(29/10) - v^2*(M + (4/11)/v*p) ≤ 2*v*w - v^2*M := by
  have eq : v^2*((4/11)/v) = v*(4/11) := by field_simp; ring
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 2*v by positivity),
    congrArg (fun r => r*p) eq]

theorem point_score (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D)
    (hx : x ∈ roots G D U) (hy : y ∈ G.N x)
    (R : Space (r.π x y) x y) :
    let v := Uniform.v (s G D x)
    let S := Z R.val x y (r.η x y)
    2*v*(29/10)*(S.card:ℝ) - v^2 *
       (∑ z ∈ S, (T2 G D (failureWeight G D x) z + ((4/11)/v)*G.p D z)) ≤
       ∑ z ∈ S, score G D U x z := by
  intro v S
  have vp := (v_bounds h hd (mem_filter.mp hx).2).1
  have eq : 2*v*(29/10)*(S.card:ℝ) = ∑ _z ∈ S, 2*v*(29/10) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [eq,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun _ hz => compare vp (W_lower r (mem_filter.mp hx).1 hy R hz)

theorem blank_cost (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D)
    (hx : x ∈ roots G D U) (hy : y ∈ G.N x) :
    let v := Uniform.v (s G D x)
    let b := (4/11)/v
    2*v*(29/10)*((1-q r x y)*D) - v^2 *
        (D * failureCost G (r.π x y) x y (r.η x y) (failureWeight G D x) b) ≤
      ∑ z, score G D U x z * prob r x y z := by
  intro v b
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have p := Post.avg_mono (point_score h hd r hx hy)
  rw [Post.avg_sub,Post.avg_mul,Post.avg_mul,mean_Z (r.frame x y hy) (r.η x y) (by omega),
    mul_one] at p
  rw [score_avg,failureCost,← mul_assoc (D:ℝ) (1/(D:ℝ)),mul_one_div_cancel dp.ne',one_mul]
  exact p

private theorem scalar {m : ℕ} {d D q α T : ℝ} (dp : 0 < d) (Dp : 0 < D)
    (mp : 0 < (m:ℝ)) (sum : (m:ℝ)+d=D) (vp : 0 < Uniform.v (d/D)) :
    let s := d/D
    let v := Uniform.v s
    D^2/d * Uniform.Q m s (1/m) q α T =
      2*v*(29/10)*((1-q)*D) - v^2 *
        (D * (Uniform.X m s (1/m) q α T + ((4/11)/v) * (s-q-1/D))) := by
  intro s v
  have eq : (1-s)*(1/(m:ℝ)) = 1/D := by
    unfold s
    field_simp
    linarith only [congrArg (fun r => r*D) sum]
  unfold Uniform.Q
  rw [eq]
  have h : D^2/d*s = D := by unfold s; field_simp; ring
  have vv : 0 < v := vp
  change D^2/d * (s*v*(2*(29/10*(1-q)-2/11*(s-q-1/D)) -
    v*Uniform.X m s (1/m) q α T)) = _
  rw [← mul_assoc,← mul_assoc,h]
  field_simp
  ring

theorem per_blank (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D)
    (hx : x ∈ roots G D U) (hy : y ∈ G.N x) :
    (D:ℝ)^2/G.deg x * reward r x y ≤ ∑ z, score G D U x z * prob r x y z := by
  have m := (mem_filter.mp hx).2
  have mp : 0 < (G.p D x:ℝ) := by exact_mod_cast (show 0 < G.p D x by omega)
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have dg : 0 < (G.deg x:ℝ) := Nat.cast_pos.mpr (h.deg_pos x)
  have eq : (G.p D x:ℝ) + G.deg x = D := by
    exact_mod_cast (show G.p D x + G.deg x = D from Nat.sub_add_cancel (h.cap x))
  have vp := (v_bounds h hd m).1
  have cost := lemma_4_3_weights h hd (r.frame x y hy) (r.miss x y hy) m
  refine le_trans ?_ (blank_cost h hd r hx hy)
  simp only [reward,s]
  rw [scalar dg dp mp eq vp]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left cost dp.le) (sq_nonneg _)) _

end Failure
end
end V6.Uni