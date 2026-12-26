import V6.UniYMass
import V6.UniYDest

/-! The two source contributions, first from all walks weighted by b,
then from the selected destinations weighted by ℓ. -/
namespace V6.Uni.YProof
open Color Graph Graph.Chain Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z v : V}

private theorem sum_rev (hx : x ∈ U) {C : Finset V} (sub : C ⊆ G.N x)
    (u w : V → ℝ) (a d : ℝ) :
    (∑ v, mass D u C x v * (a*Y G U v - d*T G D w v)) =
      u x/(D:ℝ) * ((C.card:ℝ)*(a*(7/4)) - d*(through G w C / (D:ℝ))) := by
  simp only [mass,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum]
  have h : (∑ v ∈ C, (a*Y G U v - d*T G D w v)) =
      ∑ v ∈ C, (a*(7/4) - d*T G D w v) := by
    exact sum_congr rfl fun v hv => by rw [Y_at hx (sub hv)]
  rw [h,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  simp only [T,← sum_div,through]

theorem short_eq (hx : x ∈ U) :
    (∑ v, short G D U x v) = Uniform.bWeight (G.p D x) *
      (2*(11/40)*(7/4)*s G D x - (11/40)^2*T2 G D (b G D U) x) := by
  unfold short
  rw [sum_rev hx (Subset.rfl : G.N x ⊆ G.N x)]
  rw [show b G D U x = Uniform.bWeight (G.p D x) from if_pos hx]
  unfold T2 through s Graph.deg
  ring

theorem long_eq (hx : x ∈ U) {C : Finset V} (sub : C ⊆ G.N x) :
    (∑ v, long G D U C x v) =
      Uniform.ell D (G.p D x)*(2*mu G D x*pay G D (weight G D U x) C) := by
  have eq (v) : long G D U C x v = mass D (L G D U) C x v *
      (2*mu G D x*Y G U v - (2*mu G D x*(11/40))*T G D (weight G D U x) v) := by
    unfold long
    ring
  simp_rw [eq]
  rw [sum_rev hx sub,show L G D U x = Uniform.ell D (G.p D x) from if_pos hx]
  unfold pay
  ring

theorem E_eq (h : G.Critical D) (hd : 36 ≤ D) (x : V) :
    ShortCost.E D (G.p D x) = Uniform.E (G.p D x) (s G D x) := by
  have p : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have eq : 1-(G.p D x:ℝ)/D = s G D x := by
    rw [s,Graph.p,Nat.cast_sub (h.cap x)]
    field_simp
  have iff : ((G.p D x:ℝ) < 12) ↔ G.p D x ≤ 11 := by
    rw [show ((G.p D x:ℝ) < 12) ↔ G.p D x < 12 by norm_cast]
    omega
  simp only [ShortCost.E,Uniform.E,eq,iff]

theorem short_bound (h : G.Critical D) (hd : 36 ≤ D) (hx : x ∈ U) :
    Uniform.bm (G.p D x) (s G D x) ≤ ∑ v, short G D U x v := by
  rw [short_eq hx,Uniform.bm]
  by_cases root : 3 ≤ G.p D x
  · have ub := lemma_4_2 h hd root (b G D U) (fun t => (b_range G D U t).1)
      (fun t => (b_range G D U t).2.1) (fun t => (b_range G D U t).2.2)
    rw [E_eq h hd] at ub
    have p := (b_range G D U x).1
    rw [b,if_pos hx] at p
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_left ub (sq_nonneg _))) p
  have q : (G.p D x:ℝ) ≤ 2 := by exact_mod_cast (show G.p D x ≤ 2 by omega)
  have em : Uniform.bWeight (G.p D x) = 0 := by
    rw [Uniform.bWeight,max_eq_right (sub_nonpos.mpr q),min_eq_left (by norm_num)]
  simp [em]

end
end V6.Uni.YProof
