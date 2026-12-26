import V6.FailSelectFixed
import V6.FailPairActual

/-! Deduction of the fixed-range admissibility predicate of the
aggregate loss estimate, with the original edge in the row. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}


theorem Base.allowed (s : Base P x y z w a e β true R W l)
    (t₀ : Terminal P x y z w t (excluded P x a e true W) g)
    (dm : d ∈ tests P x y z w t a e β true R W g) :
    FailWalk.Allowed P x R d t (z,w) :=
  ⟨g,β,t₀.edge,(fixed_test_info dm).2.1,fixed_outside t₀.free,
    (fixed_test_info dm).1,s.fixed_charged t₀ dm⟩

end
end V6.FailSelect
