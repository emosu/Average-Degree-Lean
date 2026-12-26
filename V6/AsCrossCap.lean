import V6.AsCross

/-! Equation (as:cap) for the actual choices in Appendix B. -/
namespace V6.Asym
open Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x t : V}


theorem R_nonneg (G : Graph V) (D : ℕ) (t : V) : 0 ≤ R G D t := by
  unfold R Weights.R
  split
  · rename_i h
    exact sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ G.p D t))
  exact le_rfl

theorem R_zero (ht : t ∈ roots G D) : R G D t = 0 := by
  have := mem_roots.mp ht
  exact if_neg (by omega : ¬ (3 ≤ G.p D t ∧ G.p D t ≤ 12))

theorem ell_zero (ht : t ∉ roots G D) : ell G D t = 0 :=
  if_neg (mt mem_roots.mpr ht)

theorem ell_nonneg (hd : 20 ≤ D) (G : Graph V) (t : V) : 0 ≤ ell G D t := by
  by_cases ht : t ∈ roots G D
  · have h := (FailWalk.load_bounds hd G t).1
    change 0 ≤ R G D t + ell G D t at h
    rwa [R_zero ht,zero_add] at h
  exact (ell_zero ht).ge

theorem ell_bound (h : G.Critical D) (ht : t ∈ roots G D) :
    ell G D t ≤ Weights.u ((G.deg t:ℝ)/D)*D := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((h.deg_pos t).trans_le (h.cap t))
  unfold ell Weights.ell Weights.L₀ Weights.u
  rw [if_pos (mem_roots.mp ht),min_mul_of_nonneg _ _ dp.le,sub_mul,div_mul_cancel₀ _ dp.ne',
    one_mul,Graph.p,Nat.cast_sub (h.cap t)]
  exact (sub_le_self _ zero_le_one).trans_eq (by rw [show (2:ℝ)*D/3 = 2/3*D by ring])

theorem cap (h : G.Critical D) (hx : x ∈ roots G D) (ht : t ∈ roots G D)
    (fx : G.p D x ≤ M) (ut : M < G.p D t) :
    Weights.u ((G.deg t:ℝ)/D) * a G D M x t ≤ 1/6 := by
  obtain ⟨_,_,_,_,_,_,hx',_⟩ := valid h hx M
  obtain ⟨_,_,_,_,_,_,_,ht'⟩ := valid h ht M
  have vx : v G D M x = Weights.vf := (hx' fx).1
  have vt : 0 ≤ v G D M t/Weights.vf - 1 := sub_nonneg.mpr
    ((one_le_div (by norm_num [Weights.vf] : 0 < Weights.vf)).mpr (ranges h ht M).1)
  rw [a,vx,max_eq_left vt]
  exact (ht' ut).2.2.2.2.2.2.1

theorem load_le (h : G.Critical D) (hd : 20 ≤ D) (hx : x ∈ roots G D) (M : ℕ) (t : V) :
    0 ≤ load G D M x t ∧ load G D M x t ≤ FailWalk.loadWeight G D t := by
  change 0 ≤ a G D M x t * ell G D t + R G D t ∧
    a G D M x t * ell G D t + R G D t ≤ R G D t + ell G D t
  by_cases ht : t ∈ roots G D
  · obtain ⟨ap,au,_⟩ := a_bounds h hx ht M
    have lp := ell_nonneg hd G t
    exact ⟨add_nonneg (mul_nonneg ap lp) (R_nonneg _ _ _),
      (add_le_add (mul_le_of_le_one_left lp au) le_rfl).trans_eq (add_comm _ _)⟩
  simpa only [ell_zero ht,mul_zero,zero_add,add_zero,le_refl,and_true] using R_nonneg G D t

theorem load_bounds (h : G.Critical D) (hd : 20 ≤ D) (hm : 12 ≤ M) (lim : 6*M ≤ D)
    (hx : x ∈ roots G D) (t : V) :
    0 ≤ load G D M x t ∧ load G D M x t ≤ FailWalk.Batch.reference G D t ∧
    load G D M x t ≤ alpha G D M x*D := by
  obtain ⟨p,q⟩ := load_le h hd hx M t
  obtain ⟨_,r,b⟩ := FailWalk.load_bounds hd G t
  refine ⟨p,q.trans r,?_⟩
  unfold alpha
  split
  · rename_i fx
    by_cases sm : G.p D t ≤ M
    · have n : (6:ℝ)*M ≤ D := by exact_mod_cast lim
      have u : FailWalk.Batch.reference G D t ≤ (M:ℝ) := Nat.cast_le.mpr ((Nat.sub_le _ _).trans sm)
      exact (q.trans r).trans (u.trans (by linarith))
    have ht : t ∈ roots G D := mem_roots.mpr (by omega)
    have c := cap h hx ht fx (not_le.mp sm)
    rw [load,R_zero ht,add_zero]
    have b' := mul_le_mul_of_nonneg_left (ell_bound h ht) (a_bounds h hx ht M).1
    rw [← mul_assoc] at b'
    rw [mul_comm] at c
    exact b'.trans (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg _))
  · exact q.trans b

theorem alpha_bounds (G : Graph V) (D M : ℕ) (x : V) :
    0 ≤ alpha G D M x ∧ alpha G D M x ≤ 2/3 := by
  unfold alpha
  split <;> norm_num

end
end V6.Asym
