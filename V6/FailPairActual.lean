import V6.FailPairSum
import V6.FailSelectOpen
import V6.LateScore

/-! Admissible charged walks at a fixed deficiency. The last two
losses refer to the actual sweep experiment on the colorings after
the first conversion and after the entire preparation. -/
namespace V6.FailWalk
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t u : V}
    {d i η : Fin D} {A I : Finset (Fin D)}
    {Z S : Finset V} {W : V → Finset (Fin D)}
    {G : Graph V} {R : Fin D → V → Finset (V × V)} {r b ω : ℝ}

open Row DCount
variable {z w : V} {β g j : Fin D} {p : V × V}

def Allowed (P : Color V D) (x : V) (I : Finset (Fin D)) (d : Fin D)
    (t : V) (p : V × V) :=
  ∃ g β, P.edge p.2 t g ∧ d ∉ P.missing x ∧ g ∉ P.missing x ∧ P.miss t d ∧
    Charged P x p.2 t I g d (actual_open P x p.1 p.2 t β g d)

end
end V6.FailWalk
