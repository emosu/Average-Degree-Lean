import V6.FailSelectLoss
import V6.FailSelectMean

/-! Section 8. A label appears at most once in tests, even if it
admits more than one witness for its charge. No data of a padded
opening is required in the two-sweep alternative. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}


def Tested (P : Color V D) (x y z w t : V) (a e β : Fin D) (fixed : Bool)
    (R W : Finset (Fin D)) (g d : Fin D) : Prop :=
  (∃ B I O, opening P B x y z w a e R W I O ∧ padOK fixed I ∧ g ∉ I ∪ O ∧
    d ∈ charges P x w t a e β fixed R W I O g) ∨
  (∃ Q : Finset (Fin D), Q.card ≤ 2 ∧ (fixed = true → Disjoint Q (P.missing x)) ∧
    Closed P x y z w a e β R W Q ∧ g ∉ Q ∧ d ∉ Q ∧
    ∀ i S, Test P x w t (restrictions (deny P x R W) Q a e β) {a,e} g d i S →
      LateLoss P x z w t β g d i S)

def tests (P : Color V D) (x y z w t : V) (a e β : Fin D) (fixed : Bool)
    (R W : Finset (Fin D)) (g : Fin D) :=
  (lateLabels P x t a e β fixed W ∅).filter (Tested P x y z w t a e β fixed R W g)

theorem charge_subset (op : opening P B x y z w a e R W I O) (pd : padOK fixed I)
    (ng : g ∉ I ∪ O) :
    charges P x w t a e β fixed R W I O g ⊆ tests P x y z w t a e β fixed R W g := by
  intro d dm
  refine mem_filter.mpr ⟨?_,.inl ⟨B,I,O,op,pd,ng,dm⟩⟩
  obtain ⟨m,n⟩ := mem_sdiff.mp (mem_filter.mp dm).1
  simp only [lateLabels,mem_sdiff,omissions,mem_insert,mem_union,not_or,union_empty] at n ⊢
  exact ⟨m,n.1,n.2.1⟩

theorem late_subset (c : Closed P x y z w a e β R W Q) (qs : Q.card ≤ 2)
    (dq : fixed = true → Disjoint Q (P.missing x))
    (s : Base P x y z w a e β fixed R W l)
    (t₀ : Terminal P x y z w t (excluded P x a e fixed W) g) (ng : g ∉ Q) :
    lateLabels P x t a e β fixed W Q ⊆ tests P x y z w t a e β fixed R W g := by
  intro d dm
  simp only [lateLabels,mem_sdiff,mem_insert,mem_union,not_or] at dm
  refine mem_filter.mpr ⟨?_,.inr ⟨Q,qs,dq,c,ng,dm.2.2.2,fun _ _ => c.loss_test s t₀ ng⟩⟩
  simp only [lateLabels,mem_sdiff,union_empty,mem_insert,not_or]
  exact ⟨dm.1,dm.2.1,dm.2.2.1⟩

theorem Selected.cover (sel : Selected P x y z w a e β fixed R W X Q)
    (s : Base P x y z w a e β fixed R W l)
    (ht : t ∈ X) (t₀ : Terminal P x y z w t (excluded P x a e fixed W) g)
    (ng : g ∉ Q) :
    (P.missing t).card ≤ (tests P x y z w t a e β fixed R W g).card +
      (excluded P x a e fixed W).card + 10 := by
  by_cases hg : g ∈ retained P x y z w a e β fixed R W X
  · have dq : fixed = true → Disjoint Q (P.missing x) := by
      rintro rfl
      exact sel.fixed_out
    have cnt := card_le_card (late_subset (sel.closed s hg ng) sel.size dq s t₀ ng)
    have := sel.late_size t
    omega
  obtain ⟨B,I,O,op,pd,gn,hc⟩ := discarded ht t₀ hg
  exact hc.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (card_le_card (charge_subset op pd gn)) _) _)

theorem Base.select_large [Fintype V] (s : Base P x y z w a e β fixed R W l) (X : Finset V) :
    ∃ Q : Finset (Fin D), Selected P x y z w a e β fixed R W X Q ∧ Q.card ≤ 2 ∧
      (Retain.Ready P x e β → Q.card ≤ 1) ∧
      ∀ t ∈ X, ∀ g, Terminal P x y z w t (excluded P x a e fixed W) g → g ∉ Q →
        (P.missing t).card ≤ (tests P x y z w t a e β fixed R W g).card +
          (excluded P x a e fixed W).card + 10 := by
  obtain ⟨Q,sel⟩ := s.row_choice X
  exact ⟨Q,sel,sel.size,sel.initial,fun _ ht _ t₀ ng => sel.cover s ht t₀ ng⟩

end
end V6.FailSelect
