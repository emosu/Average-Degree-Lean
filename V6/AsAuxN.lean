import V6.AsAuxTerminal

/-! Expand the intermediate energy with the actual charge N. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {G : Graph V} {D : ℕ} {x y z : V}
    {P : Color V D} {e : Fin D} {I : Finset (Fin D)} {ε : ℝ}

namespace Aux


def reward (G : Graph V) (D : ℕ) (y : V) :=
  2*(6/25)*D' G D y - (6/25)^2*(11/12)*T G D (b₀ G D) y

def rewardBound (q : ℝ) :=
  2*(6/25)*((99/100-6/25)*q - 1/20) - 11/12*(6/25)^2*q

theorem n_cap (h : G.Critical D) (c : ∀ x, Choice G D x ε) (y : V) :
    N G D c y ≤ 11/12 * T G D (b₀ G D) y := by
  rw [← T_smul]
  exact (N_le h c y).trans (T_mono G D (fun t => (R_bounds G D t).1) _)

theorem energy_n (h : G.Critical D) (c : ∀ x, Choice G D x ε) :
    (∑ x, R G D x * ((∑ y ∈ (c x).X, reward G D y)/D)) ≤
      Uni.energy (D' G D) (fun y => 6/25*N G D c y) := by
  rw [← N_sum]
  refine sum_le_sum fun y _ => ?_
  have ca := mul_le_mul_of_nonneg_left (n_cap h c y) (N_nn G D c y)
  unfold reward
  dsimp only
  linarith only [ca]

theorem D_lower (h : G.Critical D) (y : V) :
    99/100 - 6/25 - 1/20*(G.p D y:ℝ) ≤ D' G D y := by
  have one : T G D (fun t => Weights.I (G.p D t)) y ≤ 1 :=
    T_unit h (fun t => by unfold Weights.I; split <;> norm_num) y
  unfold D' D1
  linarith only [one,le_max_right (6/25:ℝ) (99/100 - 1/20*G.p D y)]

theorem chosen_D (h : G.Critical D) (ep : 0 ≤ ε) (c : Choice G D x ε) :
    (99/100 - 6/25) * c.q - 1/20 * (1+ε) ≤ (∑ y ∈ c.X, D' G D y)/D := by
  have le := div_le_div_of_nonneg_right (sum_le_sum (s:=c.X) fun y _ => D_lower h y)
    (Nat.cast_nonneg (α:=ℝ) D)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sub_div,
    mul_comm (c.X.card:ℝ),mul_div_assoc,mul_div_assoc] at le
  exact (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (first_cost h ep c)
    (by norm_num : (0:ℝ) ≤ 1/20))).trans le

theorem reward_bound (h : G.Critical D) (hd : 20 ≤ D) (ep : 0 ≤ ε) (c : Choice G D x ε) :
    rewardBound c.q ≤ (∑ y ∈ c.X, reward G D y)/D + ε + 1/D := by
  unfold reward rewardBound
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sub_div,mul_div_assoc,mul_div_assoc]
  have t := terminal h hd ep c
  rw [show (12:ℝ)/D = 12*(1/D) by ring] at t
  linarith only [chosen_D h ep c,t,ep,show (0:ℝ) ≤ 1/D by positivity]

end Aux
end
end V6.Asym
