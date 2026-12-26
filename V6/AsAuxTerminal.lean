import V6.AsAuxBase

/-! First and second terminal estimates at the selected destinations. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {G : Graph V} {D : ℕ} {x y z : V}
    {P : Color V D} {e : Fin D} {I : Finset (Fin D)} {ε : ℝ}

namespace Aux


theorem first_cost (h : G.Critical D) (ep : 0 ≤ ε) (c : Choice G D x ε) :
    (∑ y ∈ c.X, (G.p D y:ℝ))/D ≤ 1+ε := by
  obtain ⟨z,hz,_,first,_⟩ := c.valid
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  rw [div_le_iff₀ dp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.cap x)) (by positivity))
  rw [← div_le_iff₀ (Nat.cast_pos.mpr (h.deg_pos x))]
  exact first.trans (by linarith)

theorem terminal (h : G.Critical D) (hd : 20 ≤ D) (ep : 0 ≤ ε) (c : Choice G D x ε) :
    (∑ y ∈ c.X, T G D (b₀ G D) y)/D ≤ c.q + ε + 12/D := by
  obtain ⟨z,hz,_,_,all⟩ := c.valid
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  have dx : (0:ℝ) < G.deg x := Nat.cast_pos.mpr (h.deg_pos x)
  have w := (all (b₀ G D) 1 0 12 0 le_rfl zero_le_one (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (fun t => by rw [one_mul]; exact (b₀_range hd G t).2.1)
    (fun t => by rw [zero_mul,zero_add]; exact (b₀_range hd G t).2.2)).1
  have bound : walks G x c.X (b₀ G D) / ((G.deg x:ℝ)*D) ≤ c.q + ε := by
    refine w.trans ?_
    change (1-z)*c.q*1 + 2/3*z*0 + ε ≤ _
    linarith only [mul_nonneg hz c.bounds.1]
  have cnt : (∑ y ∈ c.X, ∑ t ∈ G.N y, b₀ G D t) =
      walks G x c.X (b₀ G D) + c.X.card * b₀ G D x := by
    rw [walks,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_congr rfl fun y hy => (sum_erase_add _ _ (mem_N.mpr (G.symm (mem_N.mp (c.sub hy))))).symm
  have qn := c.bounds.1
  have core : walks G x c.X (b₀ G D)/((D:ℝ)*D) ≤ c.q + ε :=
    (div_le_iff₀ (mul_pos dp dp)).mpr (((div_le_iff₀ (mul_pos dx dp)).mp bound).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap x)) dp.le)
        (add_nonneg qn ep)))
  have returned : (c.X.card:ℝ)*b₀ G D x/((D:ℝ)*D) ≤ 12/D := by
    rw [← div_div,mul_comm, mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (b₀_range hd G x).1
        (q_unit h c)).trans (b₀_range hd G x).2.2) dp.le
  simp only [T,← sum_div,div_div,cnt,add_div]
  exact add_le_add core returned

theorem chosen_F (h : G.Critical D) (hd : 20 ≤ D) (ep : 0 ≤ ε) (c : Choice G D x ε) :
    (∑ y ∈ c.X, T G D (auxF G D) y)/D ≤ Weights.σ * (c.q + ε + 12/D) := by
  have cmp (y : V) : T G D (auxF G D) y ≤ Weights.σ * T G D (b₀ G D) y := by
    rw [← T_smul]
    exact T_mono G D (fun t => (F_bounds G D t).2.1) y
  refine (div_le_div_of_nonneg_right (sum_le_sum (s:=c.X) fun y _ => cmp y)
    (Nat.cast_nonneg _)).trans ?_
  rw [← mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (terminal h hd ep c) constants.1

end Aux
end
end V6.Asym
