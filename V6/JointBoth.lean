import V6.JointWalkSum
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}
variable {δ : Fin D} {C H : Finset (Fin D)} {l n r b N : ℕ}
variable {X : Finset V} {h M : ℕ}
variable {g κ A₀ : ℝ} {wt : V → ℝ}
set_option maxHeartbeats 1600000

theorem both (crit : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (rg : Range P x I R fixed l b h M) (hh : 0 < h)
    (hi : fixed = false → I = P.missing x)
    (threshold : fixed = true → Real.log D ≤ (M:ℝ))
    (p : Plan P x y e fixed I l (primed G P x y e fixed I l)) :
    let X := primed G P x y e fixed I l
    let d := (G.deg x:ℝ)
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ d ∧
      atCost G P x y e fixed I l/d ≤ 1-c/d+firstError G P x y e fixed I l/d ∧
      ∀ (wt : V → ℝ) (g κ A₀ : ℝ), 0 ≤ g → 0 ≤ κ → 0 ≤ A₀ →
      (∀ t, wt t ≤ g * L₀ G D t) → (∀ t, wt t ≤ κ * L₀ G D t + A₀) →
      walks G x X wt/(d*D) ≤ (1-c/d)*(X.card/(D:ℝ))*g + 2/3*(c/d)*κ +
        g*(1/h + bill b M/D + costError G p/(d*D)) + A₀/D := by
  intro X d
  obtain ⟨j,hj,step,cap,_,sup'⟩ := witness crit f rg hh e
  let C := layer P x y e X I R fixed l M j
  let C' := layer P x y e X I R fixed l M (j+1)
  have ub : (C'.card:ℝ) ≤ d := Nat.cast_le.mpr (Nat.le_of_succ_le cap)
  refine ⟨C'.card,Nat.cast_nonneg _,ub,first_inequality crit f he (rg.room hj) hi sup',?_⟩
  intro wt g κ A₀ hg hk ha hw hw'
  have dp : 0 < d := Nat.cast_pos.mpr (crit.deg_pos x)
  have dD : d ≤ D := Nat.cast_le.mpr (crit.cap x)
  have cs : (h:ℝ)*C'.card ≤ h*(C.card:ℝ)+d := by
    change h*C'.card ≤ h*C.card + G.deg x at step
    unfold d
    exact_mod_cast step
  exact normalize_second dp (dp.trans_le dD) (by exact_mod_cast hh : (1:ℝ) ≤ h)
    (Nat.cast_nonneg X.card) (Nat.cast_le.mpr (size_primed f)) dD ub cs hg ha
    (walk_sum crit f rg hj.le threshold p hg hk ha hw hw')

theorem bootstrap (crit : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (rg : Range P x I R fixed l b h M) (hh : 0 < h)
    (hi : fixed = false → I = P.missing x)
    (threshold : fixed = true → Real.log D ≤ (M:ℝ))
    (p : Plan P x y e fixed I l (primed G P x y e fixed I l)) :
    let d := (G.deg x:ℝ)
    Yraw G P x y e fixed I l/(d*D) ≤ 3 + bill b M/D + costError G p/(d*D) := by
  intro d
  obtain ⟨c,cp,cd,_,bound⟩ := both crit f he rg hh hi threshold p
  have q := bound (L₀ G D) 1 1 0 zero_le_one zero_le_one le_rfl
    (by simp) (by simp)
  have dp : 0 < d := Nat.cast_pos.mpr (crit.deg_pos x)
  have dp' := dp.trans_le (show d ≤ D from Nat.cast_le.mpr (crit.cap x))
  have hp : (1:ℝ) ≤ h := by exact_mod_cast hh
  have a : 1/(h:ℝ) ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le hp)).mpr (by simpa using hp)
  have u : c/d ≤ 1 := (div_le_one dp).mpr cd
  have v : 0 ≤ c/d := div_nonneg cp dp.le
  have z : ((primed G P x y e fixed I l).card:ℝ)/D ≤ 1 :=
    (div_le_one dp').mpr (Nat.cast_le.mpr ((size_primed f).trans (crit.cap x)))
  refine q.trans ?_
  linarith only [a,v,mul_le_mul_of_nonneg_left z (sub_nonneg.mpr u),show (0:ℝ)/D=0 by simp]

end
end V6.Joint
