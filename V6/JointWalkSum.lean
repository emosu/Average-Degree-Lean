import V6.JointWalkPoint
import V6.JointCost
import V6.JointNormalize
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

def walks (G : Graph V) (x : V) (X : Finset V) (wt : V → ℝ) :=
  ∑ v ∈ X, ∑ t ∈ (G.N v).erase x, wt t

def bill (b M : ℕ) := 6*(2*(b:ℝ)+1)*M

theorem walk_sum (crit : G.Critical D) (f : Frame G P x y)
    (rg : Range P x I R fixed l b h M) (hj : j ≤ h)
    (threshold : fixed = true → Real.log D ≤ (M:ℝ))
    (p : Plan P x y e fixed I l (primed G P x y e fixed I l))
    (hg : 0 ≤ g) (hk : 0 ≤ κ) (ha : 0 ≤ A₀)
    (hw : ∀ t, wt t ≤ g * L₀ G D t) (hw' : ∀ t, wt t ≤ κ * L₀ G D t + A₀) :
    let X := primed G P x y e fixed I l
    let C := layer P x y e X I R fixed l M j
    let C' := layer P x y e X I R fixed l M (j+1)
    walks G x X wt ≤ g*X.card*((G.deg x:ℝ)-C.card) +
      ((G.deg x:ℝ)*(bill b M*g) + C'.card*(2/3*κ*D+A₀)) + g*costError G p := by
  intro X C C'
  have sup := layer_supply f.B rg (X:=X) (fun _ hv => primed_edge hv) e hj
  have dis : Disjoint C (P.missing x) := disjoint_left.mpr fun _ hc => (sup _ hc).out
  have per := walk_point f (rg.room hj) sup p hg hk ha hw hw'
  have total := sum_le_sum fun v hv => sum_le_sum (per v hv)
  simp only [sum_add_distrib] at total
  refine total.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact unc_sum_real crit f dis (valid_rooms (rg.room hj)).1 X hg
  · rw [show bill b M*g = 6*(2*(b:ℝ)+1)*g*M by unfold bill; ring]
    exact layer_regular_sum crit f rg hj threshold p hg (by positivity)
  · simp only [← Finset.mul_sum, sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ hg
    exact add_le_add (add_le_add le_rfl (nonLocal_sum G P x y e fixed I l)) le_rfl

theorem size_primed (f : Frame G P x y) :
    (primed G P x y e fixed I l).card ≤ G.deg x :=
  card_le_card (Subset.trans (primed_subset_erase f) (erase_subset _ _))

end
end V6.Joint
