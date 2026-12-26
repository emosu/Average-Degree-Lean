import V6.FailSelectDirect
import V6.FailSelectDispatch

/-! Direct tests in the unbounded range. No charge at the last
two sweeps is required. The protected colors are removed only when
transferring the failure to the preceding level. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}

open DCount
variable [Fintype V]

theorem direct_dispatch (blank : P.Blank x y) (he : P.miss y e)
    (xt : x ≠ t) (wt : P.edge w t g) (gf : g ∉ excluded P x a e false W)
    (init : w=x ∨ w=y ∨ t=y) (dm : d ∈ P.missing t \ excluded P x a e false W)
    (yz : P.edge y z a) (wit : P.witness x y z a e false (P.missing x) (P.missing x) (l+1) W) :
    ∃ T ⊆ P.missing x, T.card ≤ 3 ∧ g ∉ T ∧ d ∉ T ∧
      ∀ i j, Draw P x g d i j → Disjoint ({i,j} : Finset (Fin D)) T →
        FirstLoss P x t g d i j ∨ TableLoss P x y z w t e g d i j l := by
  let E := excluded P x a e false W
  have ec : E.card ≤ 3 := by
    have ws : W.card ≤ 1 := by
      rcases wit with ⟨_,rfl⟩ | ⟨_,c,rfl,_⟩ <;> simp
    simp only [E,excluded,Bool.false_eq_true,if_false,union_empty]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ ws)))
  refine ⟨E ∩ P.missing x,inter_subset_right,(card_le_card inter_subset_left).trans ec,
    fun m => gf (mem_inter.mp m).1,fun m => (mem_sdiff.mp dm).2 (mem_inter.mp m).1,?_⟩
  intro i j k dj
  have mt := mem_missing.mp (mem_sdiff.mp dm).1
  rcases k.table xt.symm wt mt with hit|⟨go,loss⟩|st
  · exact .inl hit
  · have fi : i ∉ E := fun m =>
      disjoint_left.mp dj (mem_insert_self _ _) (mem_inter.mpr ⟨m,k.edge⟩)
    have eg := k.on_edge wt mt
    rw [Dispatch.first,if_neg go] at eg
    exact .inr ⟨go,eg,prefix_of_witness yz wit k.edge fi (mem_sdiff.mp dm).2,loss⟩
  exact (direct_impossible blank he xt wt gf init dm st).elim

end
end V6.FailSelect
