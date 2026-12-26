import V6.JointBoth
import V6.JointProbability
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
variable {ε T τ : ℝ} {m : ℕ}
open Loss

def JointBound (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) (T ε : ℝ) : Prop :=
  let X := primed G P x y e fixed I l
  let d := (G.deg x:ℝ)
  let U := atCost G P x y e fixed I l
  let q := X.card/(D:ℝ)
  ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ U/d ≤ 1-z+ε ∧
    ∀ (wt : V → ℝ) (g κ A₀ r : ℝ), 0 ≤ κ → κ ≤ g → g ≤ T → 0 ≤ A₀ → A₀ ≤ T →
      0 ≤ r → r ≤ T → (∀ t, wt t ≤ g * L₀ G D t) → (∀ t, wt t ≤ κ * L₀ G D t + A₀) →
      walks G x X wt/(d*D) ≤ (1-z)*q*g + 2/3*z*κ + ε ∧
      r/d*U + walks G x X wt/(d*D) ≤ max (q*g+r) (2*κ/3) + ε

theorem event_point (crit : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (rg : Range P x I R fixed l b h M) (hh : 0 < h)
    (hi : fixed = false → I = P.missing x)
    (threshold : fixed = true → Real.log D ≤ (M:ℝ))
    (p : Plan P x y e fixed I l (primed G P x y e fixed I l))
    (hT : 0 ≤ T) (hτ : 0 < τ) (ht : 1/(h:ℝ) ≤ τ) (dt : 1/(D:ℝ) ≤ τ)
    (hε : (4*T+2)*τ ≤ ε)
    (small : firstError G P x y e fixed I l/G.deg x +
      costError G p/((G.deg x:ℝ)*D) + bill b M/D ≤ τ) :
    JointBound G P x y e fixed I l T ε := by
  obtain ⟨c,hc,hc',u,w⟩ := both crit f he rg hh hi threshold p
  have dp : 0 < (G.deg x:ℝ) := Nat.cast_pos.mpr (crit.deg_pos x)
  have Dp := dp.trans_le (Nat.cast_le (α:=ℝ) |>.mpr (crit.cap x))
  have bp : 0 ≤ bill b M := by unfold bill; positivity
  have ep := costError_nonneg G p
  have fp := firstError_nonneg G P x y e fixed I l
  refine ⟨c/G.deg x,div_nonneg hc dp.le,(div_le_one dp).mpr hc',?_,?_⟩
  · have ts : τ ≤ ε := le_trans (le_mul_of_one_le_left hτ.le (by linarith : 1 ≤ 4*T+2)) hε
    exact u.trans (add_le_add_left
      (le_trans (le_trans (le_add_of_nonneg_right (div_nonneg ep (mul_pos dp Dp).le))
        (le_add_of_nonneg_right (div_nonneg bp Dp.le))) (small.trans ts)) _)
  · intro wt g κ A₀ r hk kg gt ha at' hr rt hw hw'
    exact (normalize_joint dp Dp hc hc' (hk.trans kg) gt at' hr rt fp ep bp small ht dt hε u
      (w wt g κ A₀ (hk.trans kg) hk ha hw hw')).2

end
end V6.Joint
