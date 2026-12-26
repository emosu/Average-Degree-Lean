import V6.FailSelect
import V6.FailPair

/-! The last two sweeps evaluated in the actual image of the table. -/
namespace V6.FailWalk
open Row Row.Retain
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ}

def actual_open (P : Color V D) (x z w t : V) (β g d i j : Fin D) :=
  ¬ (β ∉ P.missing x ∧ UnpaidLoss (finish P x d i g j) x z w t β i j)

end
end V6.FailWalk
