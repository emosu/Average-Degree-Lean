import V6.JointEdgeSum
import V6.JointIteration

/-! The bound at any of the allowed steps of the increasing sequence of
colors. Supply and the palette budget both follow from the range. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
    {x y t v : V} {e c δ : Fin D} {I R C K : Finset (Fin D)}
    {H : V → Fin D → Finset (Fin D)} {p q : V × V} {fixed : Bool} {j n b r l M : ℕ}

variable {h : ℕ} {g κ a : ℝ}

omit [Fintype V] in
theorem Range.edge_threshold (rg : Range P x I R fixed l b h M) :
    b+1 ≤ M := by
  have fg := factor_pos h
  have twice : 1 ≤ 2*factor h := by omega
  have sz := rg.threshold
  have low := bans_lower (j:=0) (Nat.zero_le h) b
  have le := (Nat.mul_le_mul_right (bans h b 0 + 6) twice).trans sz
  rw [one_mul] at le
  omega

theorem layer_regular_sum (crit : G.Critical D) (f : Frame G P x y)
    (rg : Range P x I R fixed l b h M) (hj : j ≤ h)
    (threshold : fixed = true → Real.log D ≤ (M:ℝ))
    (plan : Plan P x y e fixed I l (primed G P x y e fixed I l))
    (hg : 0 ≤ g) (hW : 0 ≤ 2/3*κ*D+a) :
    let X := primed G P x y e fixed I l
    let C := layer P x y e X I R fixed l M j
    let C' := layer P x y e X I R fixed l M (j+1)
    (∑ v ∈ X, ∑ t ∈ (G.N v).erase x, ∑ c,
      if P.edge v t c ∧ regular P x y v fixed I l c then
        min (g*(counts P x t e R fixed (plan.H v c) C).card) (2/3*κ*D+a) else 0) ≤
    (G.deg x:ℝ)*(6*(2*(b:ℝ)+1)*g*M) + (C'.card:ℝ)*(2/3*κ*D+a) := by
  intro X C C'
  have sup := layer_supply f.B rg (X:=X) (fun _ hv => primed_edge hv) e hj
  exact regular_sum crit f (rg.room hj) (bans_lower hj b) sup rg.edge_threshold threshold plan hg hW

end
end V6.Joint
