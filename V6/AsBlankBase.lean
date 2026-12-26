import V6.AsPrimaryPhi
import V6.AsChoiceFixed
import V6.AsCrossCap
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint FailWalk DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n k N M : ℕ} {P : Color V D} {G : Graph V}
    {x y t : V} {e : Fin D} {A I : Finset (Fin D)} {ε : ℝ}


def gainRow (G : Graph V) (D M : ℕ) (x t : V) :=
  2*v G D M x*Weights.W (G.p D t) - (v G D M x)^2 * T2 G D (load G D M x) t

def flag (c : Choice G D x ε) (y : V) : ℝ := if y ∈ c.X then 1 else 0

def inactive (G : Graph V) (D M : ℕ) (x y : V) : ℝ :=
  if G.p D x ≤ M ∧ ¬ Tp G D y ≤ Real.log D then 1 else 0

def rel (G : Graph V) (D M : ℕ) (ε : ℝ) (x : V) := slack G D M ε x + ε

structure RowBound (G : Graph V) (D M : ℕ) (x y : V) (c : Choice G D x ε)
    (h τ : V → ℝ) : Prop where
  pos : ∀ t, 0 ≤ h t
  valid : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1
  total : ∀ t, h t + τ t ≤ 1
  size : T G D τ y ≤ c.q + rel G D M ε x
  bound :
    phi G D M x c.q + 2*j G D M x*flag c y*c.q ≤
      T G D (fun t => h t*gainRow G D M x t) y +
      j G D M x*flag c y * T G D (fun t => τ t*Weights.W (G.p D t)) y +
      j G D M x*flag c y * T G D (fun t => Weights.ψ (G.p D t)) y +
      2*flag c y*((G.p D y:ℝ)/D) +
      12*ε + 8*slack G D M ε x + 10*inactive G D M x y

theorem flag_bounds (c : Choice G D x ε) (y : V) : 0 ≤ flag c y ∧ flag c y ≤ 1 := by
  unfold flag; split <;> norm_num

theorem slack_nn (G : Graph V) (D M : ℕ) (ep : 0 ≤ ε) (x : V) :
    0 ≤ slack G D M ε x := by unfold slack spot; split <;> positivity


end
end V6.Asym