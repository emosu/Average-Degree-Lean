import V6.FailSelectLarge
import V6.RetainUnpaidCore

/-! A closed row relative to Q is one for which no opening can avoid Q.
Use Q empty for a row without openings. The original first color
is forced outside in either case. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}


structure Closed (P : Color V D) (x y z w : V) (a e β : Fin D)
    (R W Q : Finset (Fin D)) : Prop where
  beta : β ∉ Q
  outside : β ≠ e ∧ β ∉ P.missing x
  blocked : ∀ B I O, opening P B x y z w a e R W I O → ¬ Disjoint Q (I ∪ O)

theorem Selected.closed (sel : Selected P x y z w a e β fixed R W X Q)
    (s : Base P x y z w a e β fixed R W l)
    (hg : g ∈ retained P x y z w a e β fixed R W X) (ng : g ∉ Q) :
    Closed P x y z w a e β R W Q := by
  have no : ¬ Retain.Ready P x e β := by
    intro rd
    have h := sel.initial rd
    rw [sel.full _ hg ng] at h
    omega
  exact ⟨fun m => s.ne_beta (sel.sub m) rfl,
    by simpa only [Retain.Ready,mem_insert,not_or] using no, sel.blocked g hg ng⟩

theorem Base.closed (s : Base P x y z w a e β fixed R W l)
    (no : ¬ ∃ B I O, opening P B x y z w a e R W I O) :
    Closed P x y z w a e β R W ∅ := by
  have nr : ¬ Retain.Ready P x e β := fun r => no ⟨_,_,_,s.ready_admit r⟩
  exact ⟨by simp, by simpa only [Retain.Ready,mem_insert,not_or] using nr,
    fun _ _ _ op _ => no ⟨_,_,_,op⟩⟩

def lateLabels (P : Color V D) (x t : V) (a e β : Fin D) (fixed : Bool)
    (W Q : Finset (Fin D)) :=
  P.missing t \ insert β (excluded P x a e fixed W ∪ Q)

theorem late_cover (P : Color V D) (x t : V) (a e β : Fin D) (fixed : Bool)
    (W Q : Finset (Fin D)) :
    (P.missing t).card = (lateLabels P x t a e β fixed W Q).card +
      (P.missing t ∩ insert β (excluded P x a e fixed W ∪ Q)).card :=
  (card_sdiff_add_card_inter _ _).symm

theorem Selected.late_size (sel : Selected P x y z w a e β fixed R W X Q) (t : V) :
    (P.missing t).card ≤ (lateLabels P x t a e β fixed W Q).card +
      (excluded P x a e fixed W).card + 3 := by
  have c : (P.missing t ∩ insert β (excluded P x a e fixed W ∪ Q)).card ≤
      (excluded P x a e fixed W).card + 2 + 1 :=
    (card_le_card inter_subset_right).trans ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_union_le _ _).trans (Nat.add_le_add_left sel.size _))))
  have := late_cover P x t a e β fixed W Q
  omega

theorem Base.protected_subset (s : Base P x y z w a e β fixed R W l) :
    protectedSet (deny P x R W) a e ⊆ excluded P x a e fixed W := by
  unfold protectedSet excluded deny
  apply insert_subset_insert
  apply insert_subset_insert
  apply union_subset _ subset_union_left
  cases fixed
  · rw [s.large rfl]
    simp
  exact sdiff_subset.trans subset_union_right

theorem Base.late_free (s : Base P x y z w a e β fixed R W l)
    (hm : d ∈ lateLabels P x t a e β fixed W Q) :
    P.miss t d ∧ d ∉ restrictions (deny P x R W) Q a e β := by
  obtain ⟨dm,df⟩ := mem_sdiff.mp hm
  exact ⟨mem_missing.mp dm,fun h => df (insert_subset_insert β
    (union_subset_union s.protected_subset (Subset.refl Q)) h)⟩

theorem Base.last_free (s : Base P x y z w a e β fixed R W l)
    (t₀ : Terminal P x y z w t (excluded P x a e fixed W) g) (ng : g ∉ Q) :
    g ∉ restrictions (deny P x R W) Q a e β := by
  intro gm
  rcases mem_insert.mp gm with rfl|h
  · exact t₀.zt (P.det (P.symm s.zw) t₀.edge)
  exact t₀.free (s.protected_subset ((mem_union.mp h).resolve_right ng))

theorem Selected.fixed_out (sel : Selected P x y z w a e β true R W X Q) :
    Disjoint Q (P.missing x) := by
  refine disjoint_left.mpr fun _ h m => ?_
  obtain ⟨t,_,t₀,_⟩ := mem_retained.mp (sel.sub h)
  exact t₀.free (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ m)))

end
end V6.FailSelect
