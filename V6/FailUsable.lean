import V6.FailDrawSuccess
import V6.FailRestoreBase

/-! Section 8. Only the opening on the second further sweep can
put the outside row color on the last edge. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l : ℕ} {P Q : Color V D} {x y z w t : V}
    {a e β g d i j : Fin D} {W B K : Finset (Fin D)}

def imageRow (P : Color V D) (x : V) (β g d i j : Fin D) :=
  ((Dispatch.post P x g d i j).sweep x j β).sweep x i β

def Usable (P : Color V D) (x y z w t : V) (a e β g d i j : Fin D)
    (W : Finset (Fin D)) (l : ℕ) :=
  Restored P x y z w t a e β g d i j W l ∧
    (β ∉ P.missing x → (Dispatch.post P x g d i j).link j β x z →
      ¬ Restore.bad (imageRow P x β g d i j) x t β i)

end
end V6.FailDraw
