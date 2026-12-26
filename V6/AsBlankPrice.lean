import V6.AsBlankAdd
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint FailWalk DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n k N M : ℕ} {P : Color V D} {G : Graph V}
    {x y t : V} {e : Fin D} {A I : Finset (Fin D)} {ε : ℝ}
open FailWalk.Batch
variable {b : Bool} {r : ℝ}


def tax (z : ℝ) := (4/15)/z

theorem tax_bounds (h : G.Critical D) (hx : x ∈ roots G D) (M : ℕ) :
    0 ≤ tax (v G D M x) ∧ tax (v G D M x) ≤ 1 := by
  have pos := v_pos h hx M
  refine ⟨by unfold tax; positivity,(div_le_iff₀ pos).mpr ?_⟩
  have r := (ranges h hx M).1
  unfold Weights.vf at r
  linarith

theorem load_tax (h : G.Critical D) (hx : x ∈ roots G D) (M : ℕ) (p : ℕ) :
    2*Weights.ψ p ≤ v G D M x * price (tax (v G D M x)) p := by
  by_cases n : p = 0
  · subst p; norm_num [price,Weights.ψ]
  have pp : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have a := (Weights.common_weights p).2.2.1
  rw [Weights.I,if_neg n,max_eq_left (by linarith : (0:ℝ) ≤ p-1)] at a
  rw [price,if_neg n,mul_add,tax,mul_div_cancel₀ _ (v_pos h hx M).ne']
  linarith only [a,mul_le_mul_of_nonneg_right (ranges h hx M).1 (sub_nonneg.mpr pp)]

def billAt (G : Graph V) (D M : ℕ) (x : V) (q : ℝ) :=
  if G.p D x ≤ M then envelope (1/6) (Weights.tOf (G.p D x)) q else
    Large.target ((G.deg x:ℝ)/D) q (tax (v G D M x))

theorem phi_eq (h : G.Critical D) (hx : x ∈ roots G D) (M : ℕ) (q : ℝ) :
    phi G D M x q = 4*v G D M x*(1-q) - (v G D M x)^2*billAt G D M x q := by
  unfold phi billAt
  split
  · next fixed =>
    have hv : v G D M x = Weights.vf := by simp [v,w,Weights.choose,Weights.fixed,fixed]
    have m : (13:ℝ) ≤ G.p D x := by exact_mod_cast mem_roots.mp hx
    rw [hv,Weights.fixed_phi _ _ (by unfold Weights.tOf; apply div_nonneg zero_le_one; linarith)]
    rfl
  have pos := v_pos h hx M
  have id : (v G D M x)^2 * max (tax (v G D M x)) (1/4) = Weights.bv (v G D M x) := by
    rw [mul_max_of_nonneg _ _ (sq_nonneg _)]
    unfold Weights.bv tax
    congr 1
    · field_simp; ring
    · ring
  unfold Weights.Φ Large.target
  rw [← id]
  ring

def tab (G : Graph V) (D M : ℕ) (x t : V) :=
  T2 G D (load G D M x) t + price (tax (v G D M x)) (G.p D t)

theorem gain_test (crit : G.Critical D) (hx : x ∈ roots G D) (f : Frame G P x y)
    (ep : 0 ≤ ε) (hc : correction P x b ≤ ε)
    (paid : mean (fun q => ∑ z ∈ setZ P x y e b I l q, tab G D M x z) / D ≤
      billAt G D M x (rate P x y e b I l) + ε) :
    phi G D M x (rate P x y e b I l) ≤
      T G D (fun t => freq P x y e b I l t*gainRow G D M x t) y + 12*ε := by
  let z := v G D M x
  let F := freq P x y e b I l
  have pos : 0 < z := v_pos crit hx M
  have u : z ≤ 2 := (ranges crit hx M).2.1
  rw [← freq_sum f e b I l] at paid
  have t := T_mono G D (f:=fun t => 4*z*F t + (-(z^2))*(F t*tab G D M x t))
    (g:=fun t => F t*gainRow G D M x t) (fun t => by
      have a := mul_le_mul_of_nonneg_left (load_tax crit hx M (G.p D t))
        (mul_nonneg (freq_bounds P x y e b I l t).1 pos.le)
      dsimp only [F,z,tab,gainRow,Weights.W] at a ⊢
      linarith only [a]) y
  rw [T_add,T_smul,T_smul] at t
  rw [phi_eq crit hx M]
  have ab : 4*z*correction P x b ≤ 8*ε := (mul_le_mul_of_nonneg_left hc
    (show 0 ≤ 4*z by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) ep)
  have cd : z^2*ε ≤ 4*ε := mul_le_mul_of_nonneg_right (by nlinarith) ep
  have de := congrArg (fun r : ℝ => 4*z*r) (freq_total f e b I l)
  have pr := mul_le_mul_of_nonneg_left paid (sq_nonneg z)
  dsimp only [z,F] at t ab cd de pr
  linarith only [t,ab,cd,de,pr]

end
end V6.Asym