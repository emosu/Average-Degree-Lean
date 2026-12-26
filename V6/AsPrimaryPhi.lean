import V6.AsChoice
import V6.AsCross

/-! Numerators of the failure contribution before averaging. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x : V}
  {ε δ t q : ℝ}

def phi (G : Graph V) (D M : ℕ) (x : V) (q : ℝ) :=
  if G.p D x ≤ M then Weights.Φf (Weights.tOf (G.p D x)) q
  else Weights.Φ ((G.deg x:ℝ)/D) (Weights.u ((G.deg x:ℝ)/D)) (v G D M x) q

private theorem low_u (h : G.Critical D) (x : V) :
    0 ≤ Weights.u ((G.deg x:ℝ)/D) := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  exact le_min (sub_nonneg.mpr ((div_le_one dp).mpr (Nat.cast_le.mpr (h.cap x)))) (by norm_num)

private theorem t_bounds (hx : x ∈ roots G D) :
    0 ≤ Weights.tOf (G.p D x) ∧ Weights.tOf (G.p D x) ≤ 1/10 := by
  have m : (13:ℝ) ≤ G.p D x := by exact_mod_cast (mem_roots.mp hx)
  unfold Weights.tOf
  rw [div_le_iff₀ (show 0 < (G.p D x:ℝ)-3 by linarith)]
  exact ⟨by apply div_nonneg zero_le_one; linarith,by linarith⟩

private theorem U_le (hx : x ∈ roots G D) : Weights.U (Weights.tOf (G.p D x)) ≤ 4*Weights.vf := by
  have a := (t_bounds hx).1
  unfold Weights.U Weights.ξ Weights.ζ Weights.vf
  linarith only [a]

theorem phi_upper (h : G.Critical D) (hx : x ∈ roots G D) (M : ℕ)
    (qp : 0 ≤ q) (qu : q ≤ 1) : phi G D M x q ≤ 4*v G D M x := by
  unfold phi
  split
  · next m =>
      have vf : v G D M x = Weights.vf := (by
        unfold v w Weights.choose; rw [if_pos m]; rfl)
      rw [vf,Weights.Φf]
      have ub := mul_le_mul_of_nonneg_right (U_le hx) (sub_nonneg.mpr qu)
      have u := (t_bounds hx).2
      unfold Weights.η Weights.vf at *
      linarith only [ub,u,qp]
  let s := (G.deg x:ℝ)/D
  let a := v G D M x
  have av : 0 < a := v_pos h hx M
  have vu : a ≤ 2 := (ranges h hx M).2.1
  have sp : 0 ≤ s := by unfold s; positivity
  have up : 0 ≤ Weights.u s := low_u h _
  have cp : 0 ≤ Weights.c s := by unfold Weights.c; positivity
  have bv : Weights.bv a ≤ 4*a :=
    max_le (by linarith) (by nlinarith only [av,vu])
  have bp : 0 ≤ Weights.bv a := le_trans (by positivity) (le_max_left _ _)
  have qp' := sub_nonneg.mpr qu
  have cost : 0 ≤ a^2*s*(1+(Weights.u s+1+Weights.c s)*(1-q)) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) sp) (add_nonneg zero_le_one
      (mul_nonneg (by positivity) qp'))
  change Weights.Φ s (Weights.u s) a q ≤ 4*a
  rw [Weights.Φ]
  linarith only [cost,mul_le_mul_of_nonneg_right bv qp,mul_nonneg bp sp]

theorem phi_cap (h : G.Critical D) (hx : x ∈ roots G D) (M : ℕ)
    (qp : 0 ≤ q) (qu : q ≤ 1) :
    phi G D M x q + 2*j G D M x*q ≤ 10 := by
  have r := ranges h hx M
  have a : j G D M x ≤ 1 := r.2.2.2.1.trans (by norm_num [Weights.vf])
  have b := (mul_le_mul_of_nonneg_left qu r.2.2.1.le).trans ((mul_one _).le.trans a)
  linarith only [phi_upper h hx M qp qu,r.2.1,b]

theorem phi_shift (h : G.Critical D) (hx : x ∈ roots G D) (M : ℕ)
    (ep : 0 ≤ δ) (q : ℝ) : phi G D M x q ≤ phi G D M x (q+δ) + 8*δ := by
  unfold phi
  split
  · have bound := mul_le_mul_of_nonneg_right (U_le hx) ep
    unfold Weights.Φf
    unfold Weights.vf at bound ⊢
    linarith only [bound,ep]
  let s := (G.deg x:ℝ)/D
  let a := v G D M x
  have av : 0 < a := v_pos h hx M
  have vu : a ≤ 2 := (ranges h hx M).2.1
  have sp : 0 ≤ s := by unfold s; positivity
  have up : 0 ≤ Weights.u s := low_u h _
  have cp : 0 ≤ Weights.c s := by unfold Weights.c; positivity
  have bp : 0 ≤ Weights.bv a := le_trans (by positivity) (le_max_left _ _)
  have gain : 0 ≤ a^2*s*(Weights.u s+1+Weights.c s)*δ := by positivity
  change Weights.Φ s (Weights.u s) a q ≤ Weights.Φ s (Weights.u s) a (q+δ) + 8*δ
  unfold Weights.Φ
  linarith only [gain,mul_nonneg bp ep,mul_le_mul_of_nonneg_right vu ep]

theorem phi_replace (h : G.Critical D) (hx : x ∈ roots G D) (M : ℕ)
    (b : ℝ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (ep : 0 ≤ δ) (tle : t ≤ q+δ) :
    phi G D M x q + 2*j G D M x*b*q ≤ phi G D M x t + 2*j G D M x*b*t + 8*δ := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  have mono : Antitone (fun a : ℝ => phi G D M x a + 2*j G D M x*a) :=
    Weights.sign_condition M _ _ (mem_roots.mp hx) (by positivity)
      ((div_le_one dp).mpr (Nat.cast_le.mpr (h.cap x)))
  have jp : 0 ≤ j G D M x := (ranges h hx M).2.2.1.le
  have u := mul_nonneg (mul_nonneg jp (sub_nonneg.mpr b1)) (sub_nonneg.mpr tle)
  have m : phi G D M x (q+δ) + 2*j G D M x*(q+δ) ≤ phi G D M x t + 2*j G D M x*t := mono tle
  linarith only [m,phi_shift h hx M ep q,u,mul_nonneg (mul_nonneg jp b0) ep]

end
end V6.Asym