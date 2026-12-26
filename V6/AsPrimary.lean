import V6.AsPrimaryBase

/-! The primary term at each root after restoring the return to x. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x : V}
  {ε δ t q : ℝ}

theorem L₀_eq (h : G.Critical D) (x : V) :
    L₀ G D x = Weights.u ((G.deg x:ℝ)/D)*D := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  unfold L₀ Weights.u
  rw [min_mul_of_nonneg _ _ dp.le,sub_mul,div_mul_cancel₀ _ dp.ne',one_mul,
    Graph.p,Nat.cast_sub (h.cap x),show (2:ℝ)*D/3 = 2/3*D by ring]

namespace Choice
variable (c : Choice G D x ε)

theorem D1_total {μ : ℝ} (mp : 0 ≤ μ) :
    2*(99/100)*μ*c.q - (2*(1/20)*μ)*(∑ y ∈ c.X, (G.p D y:ℝ))/D ≤
      (∑ y ∈ c.X, 2*μ*D1 (G.p D y))/(D:ℝ) := by
  have b (m : ℕ) : 2*(99/100)*μ - (2*(1/20)*μ)*(m:ℝ) ≤ 2*μ*D1 m := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (mul_nonneg (by norm_num) mp))
    ring
  have le := sum_le_sum (s:=c.X) fun y _ => b (G.p D y)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at le
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) D))
  unfold q spot
  ring

theorem primary (h : G.Critical D) (hd : 20 ≤ D)
    (hx : x ∈ roots G D) (M : ℕ) (ep : 0 ≤ ε) :
    let μ := mu G D M x
    let j' := j G D M x
    let s := (G.deg x:ℝ)/D
    let K := Weights.K μ j' c.q
    let g := Weights.g μ j' c.q
    (2*(99/100)*μ - K*Weights.u s)*c.q - s*max (2*K/3) (c.q*g + 2*(1/20)*μ)
      - 2*ε - 24/D ≤
      (∑ y ∈ c.X, (2*μ*D1 (G.p D y) -
        T G D (fun t => Weights.bx D μ j' c.q (G.p D t)) y))/(D:ℝ) := by
  intro μ j' s K g
  let wt (t : V) := Weights.bx D μ j' c.q (G.p D t)
  let r := 2*(1/20)*μ
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  obtain ⟨_,_,jp,ju,mp,mu'⟩ := ranges h hx M
  have mh : 2/5 ≤ μ := mp
  have ml : μ ≤ 1 := mu'
  have wt_ok (t : V) := Weights.destination_weights D μ j' c.q (G.p D t)
    (by exact_mod_cast hd) mh ml jp.le ju c.bounds.1 (c.q_le_one h)
  obtain ⟨kp,kg,gu,_⟩ := wt_ok x
  have upper (t) : wt t ≤ K*L₀ G D t + 24 := (wt_ok t).2.2.2.2.2
  have gcap : g ≤ 2 := gu
  have a := c.price h ep wt g K 24 r kp kg (by linarith only [gcap])
    (by norm_num) le_rfl (by unfold r; linarith only [mh])
    (by unfold r; linarith only [ml]) (fun t => (wt_ok t).2.2.2.2.1) upper
  have bx : wt x/D ≤ K*Weights.u s + 24/D := by
    refine (div_le_div_of_nonneg_right (upper x) dp.le).trans_eq ?_
    rw [L₀_eq h,← mul_assoc,add_div,mul_div_cancel_right₀ _ dp.ne']
  have ret : c.q*(wt x/D) ≤ c.q*(K*Weights.u s) + 24/D := by
    refine (mul_le_mul_of_nonneg_left bx c.bounds.1).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (c.q_le_one h))
  have fee := c.D1_total (show 0 ≤ μ by linarith only [mh])
  rw [sum_sub_distrib,sub_div]
  unfold wt r at a
  unfold wt at ret
  unfold s at ret ⊢
  linarith only [a,fee,ret,ep]

end Choice
end
end V6.Asym