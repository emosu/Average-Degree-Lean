import V6.AsPrimary
import V6.AsPrimaryPhi

/-! Recover the expression used by the numerical parameter comparison.
In the fixed range replacing s by 1 and u by 0 costs at most 8M/Δ. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x : V}
  {ε δ t q : ℝ}

namespace Choice
variable (c : Choice G D x ε)

theorem gain_bound (h : G.Critical D) (hx : x ∈ roots G D) (M : ℕ) :
    let μ := mu G D M x
    let j' := j G D M x
    let s := (G.deg x:ℝ)/D
    let K := Weights.K μ j' c.q
    let g := Weights.g μ j' c.q
    Weights.gain M (G.p D x) s c.q ≤
      s*phi G D M x c.q + 2*j'*c.q^2 +
      ((2*(99/100)*μ - K*Weights.u s)*c.q - s*max (2*K/3) (c.q*g + 2*(1/20)*μ)) +
      8*M/D := by
  intro μ j' s K g
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  have su : s ≤ 1 := (div_le_one dp).mpr (Nat.cast_le.mpr (h.cap x))
  have sp := sub_nonneg.mpr su
  let B := max (2*K/3) (c.q*g + 2*(1/20)*μ)
  by_cases fixed : G.p D x ≤ M
  · have eq : Weights.gain M (G.p D x) s c.q =
        phi G D M x c.q + 2*j'*c.q^2 + 2*(99/100)*μ*c.q - B := by
      unfold B K g j' μ j mu w Weights.choose Weights.gain phi
      simp only [if_pos fixed]
      rfl
    have fv : v G D M x = Weights.vf := by
      unfold v w Weights.choose
      rw [if_pos fixed]
      rfl
    have low : 1-s ≤ M/(D:ℝ) := by
      have m : (G.p D x:ℝ) ≤ M := Nat.cast_le.mpr fixed
      rw [Graph.p,Nat.cast_sub (h.cap x)] at m
      unfold s
      rw [le_div_iff₀ dp,sub_mul,one_mul,div_mul_cancel₀ _ dp.ne']
      exact m
    have ph : phi G D M x c.q ≤ 4 := by
      have b := phi_upper h hx M c.bounds.1 (c.q_le_one h)
      rw [fv] at b
      exact b.trans (by norm_num [Weights.vf])
    obtain ⟨_,_,jp,ju,mp,mu'⟩ := ranges h hx M
    obtain ⟨kp,kg,gu,_⟩ := Weights.destination_weights 20 μ j' c.q 0
      le_rfl mp mu' jp.le ju c.bounds.1 (c.q_le_one h)
    have kc : K*c.q ≤ 2 := ((mul_le_mul_of_nonneg_left (c.q_le_one h) kp).trans
      (mul_one _).le).trans (kg.trans gu)
    have bp : 0 ≤ B := le_trans (div_nonneg (mul_nonneg (by norm_num) kp) (by norm_num))
      (le_max_left _ _)
    have u : Weights.u s ≤ 1-s := min_le_left _ _
    have up : 0 ≤ Weights.u s := le_min sp (by norm_num)
    have ub : K*c.q*Weights.u s ≤ 2*(1-s) :=
      (mul_le_mul_of_nonneg_right kc up).trans (mul_le_mul_of_nonneg_left u (by norm_num))
    change Weights.gain M (G.p D x) s c.q ≤
      s*phi G D M x c.q + 2*j'*c.q^2 + ((2*(99/100)*μ - K*Weights.u s)*c.q - s*B) + 8*M/D
    rw [eq,mul_div_assoc]
    linarith only [ub,low,mul_nonneg sp bp,mul_le_mul_of_nonneg_right ph sp,sp]
  · have eq : Weights.gain M (G.p D x) s c.q =
        s*phi G D M x c.q + 2*j'*c.q^2 +
        ((2*(99/100)*μ - K*Weights.u s)*c.q - s*max (2*K/3) (c.q*g + 2*(1/20)*μ)) := by
      unfold K g j' μ j mu phi v w Weights.choose Weights.gain
      simp only [if_neg fixed]
      unfold Weights.At Weights.A
      ring
    rw [eq]
    exact le_add_of_nonneg_right (by positivity)

theorem grow (h : G.Critical D) (hd : 20 ≤ D)
    (hx : x ∈ roots G D) (M : ℕ) (ep : 0 ≤ ε) :
    let μ := mu G D M x
    let j' := j G D M x
    let s := (G.deg x:ℝ)/D
    Weights.gain M (G.p D x) s c.q ≤
      s*phi G D M x c.q + 2*j'*c.q^2 +
      (∑ y ∈ c.X, (2*μ*D1 (G.p D y) -
        T G D (fun t => Weights.bx D μ j' c.q (G.p D t)) y))/(D:ℝ) +
      (2*ε + 24/D + 8*M/D) := by
  have a := c.gain_bound h hx M
  have b := c.primary h hd hx M ep
  dsimp only at a b ⊢
  linarith only [a,b]

end Choice
end
end V6.Asym