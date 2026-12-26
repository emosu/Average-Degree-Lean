import V6.AsBlankBase
import V6.AsPrimaryBase
import V6.AsProbability
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint FailWalk DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n k N M : ℕ} {P : Color V D} {G : Graph V}
    {x y t : V} {e : Fin D} {A I : Finset (Fin D)} {ε : ℝ}


theorem balance (crit : G.Critical D) (y : V) :
    (G.deg y:ℝ)/D = 1-(G.p D y:ℝ)/D := by
  have dp := (crit.deg_pos y).trans_le (crit.cap y)
  rw [Graph.p,Nat.cast_sub (crit.cap y),sub_div,div_self (Nat.cast_pos.mpr dp).ne',
    sub_sub_cancel]

theorem remaining (crit : G.Critical D) (y : V) (f : V → ℝ) (hf : ∀ t, 0 ≤ f t) :
    2*(1-T G D f y) - 2*((G.p D y:ℝ)/D) ≤
      T G D (fun t => (1-f t)*Weights.W (G.p D t)) y +
      T G D (fun t => Weights.ψ (G.p D t)) y := by
  have a := T_mono G D (f:=fun t => 2 + (-2)*f t)
    (g:=fun t => (1-f t)*Weights.W (G.p D t) + Weights.ψ (G.p D t)) (fun t => by
      dsimp only [Weights.W]
      linarith only [mul_nonneg (hf t) (Weights.common_weights (G.p D t)).1]) y
  rw [T_add,T_const,T_smul,T_add] at a
  rw [mul_div_right_comm,balance crit] at a
  linarith only [a]

theorem active_row (crit : G.Critical D) (hx : x ∈ roots G D)
    (c : Choice G D x ε) (ep : 0 ≤ ε) {f : V → ℝ} {r b : ℝ}
    (fb : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    (sz : T G D f y + r + b = 1) (bp : 0 ≤ b) (be : b ≤ ε)
    (qr : r ≤ c.q + slack G D M ε x)
    (gain : phi G D M x r ≤ T G D (fun t => f t * gainRow G D M x t) y + 12*ε) :
    RowBound G D M x y c f (fun t => 1-f t) := by
  have m := slack_nn G D M ep x
  refine ⟨fun t => (fb t).1,fun t => ⟨sub_nonneg.mpr (fb t).2,sub_le_self _ (fb t).1⟩,
    fun t => by linarith,?_,?_⟩
  · have eq : T G D (fun t => 1-f t) y = (G.deg y:ℝ)/D - T G D f y := by
      simp only [T,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_div,Graph.deg]
    rw [eq,rel,balance crit]
    linarith only [sz,be,qr,div_nonneg (Nat.cast_nonneg (α:=ℝ) (G.p D y)) (Nat.cast_nonneg (α:=ℝ) D)]
  have jp := (ranges crit hx M).2.2.1.le
  have ju : j G D M x ≤ 1 := (ranges crit hx M).2.2.2.1.trans (by norm_num [Weights.vf])
  have a := flag_bounds c y
  have u := phi_replace crit hx M _ a.1 a.2 m qr
  have w := remaining crit y f (fun t => (fb t).1)
  have t := mul_le_mul_of_nonneg_left w (mul_nonneg jp a.1)
  have p := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left a.1 ju)
    (by positivity : 0 ≤ (G.p D y:ℝ)/D)
  have np : 0 ≤ inactive G D M x y := by unfold inactive; split <;> norm_num
  have t' := mul_le_mul_of_nonneg_left (show r ≤ 1-T G D f y by linarith only [sz,bp])
    (mul_nonneg jp a.1)
  linarith only [u,gain,t,t',p,np]

theorem idle_row (crit : G.Critical D) (hx : x ∈ roots G D)
    (c : Choice G D x ε) (ep : 0 ≤ ε)
    (inactive' : G.p D x ≤ M ∧ ¬ Tp G D y ≤ Real.log D) :
    RowBound G D M x y c (fun _ => 0) (fun _ => 0) := by
  have m := slack_nn G D M ep x
  have a := flag_bounds c y
  have jp := (ranges crit hx M).2.2.1.le
  have p := c.bounds.1
  refine ⟨fun _ => le_rfl,fun _ => ⟨le_rfl,zero_le_one⟩,fun _ => by norm_num,?_,?_⟩
  · rw [T_const,rel,mul_zero,zero_div]; positivity
  have cap := phi_cap crit hx M p (c.q_le_one crit)
  have k := mul_le_mul_of_nonneg_left a.2 (mul_nonneg jp p)
  have pos := mul_nonneg (mul_nonneg jp a.1) (show 0 ≤ T G D (fun t => Weights.ψ (G.p D t)) y
    from div_nonneg (sum_nonneg fun _ _ => (Weights.common_weights _).1) (Nat.cast_nonneg _))
  have p' := mul_nonneg a.1 (by positivity : 0 ≤ (G.p D y:ℝ)/D)
  simp only [zero_mul,T_const,zero_div,mul_zero,inactive,if_pos inactive']
  linarith only [cap,k,m,ep,pos,p']

end
end V6.Asym