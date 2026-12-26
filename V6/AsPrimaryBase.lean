import V6.AsChoice
import V6.AsCross

/-! The convex bound at the chosen neighbors, with the return to x
restored explicitly. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x : V}
  {ε δ t q : ℝ}

namespace Choice
variable (c : Choice G D x ε)

theorem q_le_one (h : G.Critical D) : c.q ≤ 1 := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  exact c.bounds.2.trans ((div_le_one dp).mpr (Nat.cast_le.mpr (h.cap x)))

theorem walks_return (wt : V → ℝ) :
    (∑ y ∈ c.X, T G D wt y) =
      (walks G x c.X wt + c.X.card * wt x)/(D:ℝ) := by
  have eq (y : V) (hy : y ∈ c.X) : (∑ t ∈ G.N y, wt t) =
      (∑ t ∈ (G.N y).erase x, wt t) + wt x :=
    (sum_erase_add _ _ (mem_N.mpr (G.symm (mem_N.mp (c.sub hy))))).symm
  unfold T walks
  rw [← sum_div,sum_congr rfl eq,sum_add_distrib,sum_const,nsmul_eq_mul]

theorem price (h : G.Critical D) (ep : 0 ≤ ε) (wt : V → ℝ) (g κ A₀ r : ℝ)
    (hk : 0 ≤ κ) (kg : κ ≤ g) (gh : g ≤ 24) (ap : 0 ≤ A₀) (ah : A₀ ≤ 24)
    (rp : 0 ≤ r) (rh : r ≤ 24) (wg : ∀ t, wt t ≤ g * L₀ G D t)
    (wk : ∀ t, wt t ≤ κ * L₀ G D t + A₀) :
    r*(∑ y ∈ c.X, (G.p D y:ℝ))/D + (∑ y ∈ c.X, T G D wt y)/D ≤
      (G.deg x/(D:ℝ))*max (2*κ/3) (c.q*g+r) + ε + c.q*(wt x/D) := by
  have d : 0 < (G.deg x:ℝ) := Nat.cast_pos.mpr (h.deg_pos x)
  have dp := d.trans_le (Nat.cast_le.mpr (h.cap x))
  let s := (G.deg x:ℝ)/D
  have su : s ≤ 1 := (div_le_one dp).mpr (Nat.cast_le.mpr (h.cap x))
  obtain ⟨_,_,_,_,u⟩ := c.valid
  have b := (u wt g κ A₀ r hk kg gh ap ah rp rh wg wk).2
  rw [max_comm] at b
  have le := mul_le_mul_of_nonneg_left b (show 0 ≤ s by unfold s; positivity)
  rw [mul_add s (max _ _) ε] at le
  refine le_trans (le_of_eq ?_) (add_le_add
    (le.trans (add_le_add le_rfl (mul_le_of_le_one_left ep su))) (le_refl (c.q*(wt x/D))))
  rw [c.walks_return]
  unfold s q spot
  field_simp
  ring

theorem T_L₀ (h : G.Critical D) (ep : 0 ≤ ε) (eu : ε ≤ 1) :
    (∑ y ∈ c.X, T G D (L₀ G D) y)/(D:ℝ) ≤ 4 := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  have su := (div_le_one dp).mpr (Nat.cast_le.mpr (h.cap x))
  have l : L₀ G D x/(D:ℝ) ≤ 1 :=
    (div_le_one dp).mpr ((min_le_left _ _).trans (Nat.cast_le.mpr (Nat.sub_le _ _)))
  have b := c.price h ep (L₀ G D) 1 1 0 0 zero_le_one le_rfl
    (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
    (by simp) (by simp)
  rw [zero_mul,zero_div,zero_add,mul_one c.q,add_zero] at b
  have k : max (2*(1:ℝ)/3) c.q ≤ 1 := max_le (by norm_num) (c.q_le_one h)
  have p := (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ (G.deg x:ℝ)/D)).trans
    ((mul_one _).le.trans su)
  have r := (mul_le_mul_of_nonneg_left l c.bounds.1).trans ((mul_one _).le.trans (c.q_le_one h))
  linarith only [b,p,r,eu]

end Choice
end
end V6.Asym