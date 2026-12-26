import V6.FailSelectAllowed
import V6.FailSelectUnbounded
import V6.InitialTest

/-! Rows incident with x or y, and walks ending at y. The only
necessary protection for the contradiction is the color e, which
never occurs among the inside choices. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}

open FailWalk
variable {i : Fin D} {U : Finset (Fin D)} [Fintype V]

theorem direct_impossible (blank : P.Blank x y) (he : P.miss y e)
    (xt : x ≠ t) (wt : P.edge w t g) (gf : g ∉ excluded P x a e fixed W)
    (init : w=x ∨ w=y ∨ t=y) (dm : d ∈ P.missing t \ excluded P x a e fixed W) :
    ¬ Test P x w t ∅ ∅ g d i U := by
  intro st
  have eg : g ∉ ({e} : Finset (Fin D)) := fun m =>
    gf (mem_insert.mpr (.inl (mem_singleton.mp m)))
  have ed : d ∉ ({e} : Finset (Fin D)) := fun m =>
    (mem_sdiff.mp dm).2 (mem_insert.mpr (.inl (mem_singleton.mp m)))
  have dis : Disjoint U {e} := disjoint_singleton_right.mpr
    (fun m => blank.block.disj blank.ne blank.empty (mem_missing.mp (inside_test st m)) he)
  have test : Test P x w t {e} ∅ g d i U := restore_test eg ed dis st
  obtain ⟨J,_,full⟩ := test.full (empty_subset _)
  exact DCount.Initial.no_initial_full blank he (mem_singleton_self e)
    xt.symm wt eg (empty_subset _) init full

theorem direct_allowed (blank : P.Blank x y) (he : P.miss y e)
    (xt : x ≠ t) (wt : P.edge w t g) (gf : g ∉ excluded P x a e true W)
    (init : w=x ∨ w=y ∨ t=y) (dm : d ∈ P.missing t \ excluded P x a e true W)
    (R : Finset (Fin D)) (z : V) : FailWalk.Allowed P x R d t (z,w) :=
  ⟨g,e,wt,fixed_outside (mem_sdiff.mp dm).2,fixed_outside gf,mem_missing.mp (mem_sdiff.mp dm).1,
    .inl fun _ _ st => (direct_impossible blank he xt wt gf init dm st).elim⟩

end
end V6.FailSelect
