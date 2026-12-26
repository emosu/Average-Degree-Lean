import V6.Failure

/-! A witness of size at most one cannot be charged both as a missing
and as a present color. Neither charge is possible at a mark. -/
namespace V6.Color
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {x y : V}
  {Z : Finset V} {W : V → Finset (Fin D)}

def paid (P : Color V D) (Z : Finset V) (W : V → Finset (Fin D)) : Finset V :=
  Z.filter fun z => (W z ∩ P.missing z).Nonempty

def seen (P : Color V D) (Z : Finset V) (W : V → Finset (Fin D)) : Finset V :=
  Z.filter fun z => ∃ i ∈ W z, P.sees z i

theorem paid_zero (P : Color V D) (empty : ∀ z ∈ Z, W z = ∅) :
    (P.paid Z W).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_not_mem
  intro z hz
  obtain ⟨h, i, hi⟩ := mem_filter.mp hz
  have wi := (mem_inter.mp hi).1
  rw [empty z h] at wi
  exact not_mem_empty _ wi

variable [Fintype V]

/-- Each missing color at x determines a unique mark through y.
Different such colors give different marks since the graph is simple. -/
theorem marks_card (h : P.Blank x y) : (P.marks x y).card = (P.missing x).card := by
  have atY (i) (hi : i ∈ P.missing x) : P.sees y i := by
    by_contra g
    exact h.block.disj h.ne h.empty (mem_missing.mp hi) g
  symm
  apply card_bij (fun i hi => (atY i hi).choose)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,i,mem_missing.mp hi,(atY i hi).choose_spec⟩
  · intro i hi j hj eq
    have e := (atY i hi).choose_spec
    rw [eq] at e
    exact P.uniq e (atY j hj).choose_spec
  · intro z hz
    obtain ⟨i,hm,he⟩ := (mem_filter.mp hz).2
    have hi := mem_missing.mpr hm
    exact ⟨i,hi,P.det (atY i hi).choose_spec he⟩

theorem witness_count (h : P.Blank x y) (hd : P.deg x y x ≤ D)
    (sub : P.marks x y ⊆ Z) (one : ∀ z ∈ Z, (W z).card ≤ 1)
    (empty : ∀ z ∈ P.marks x y, W z = ∅) :
    (P.paid Z W).card + (P.seen Z W).card + (D - P.deg x y x + 1) ≤ Z.card := by
  have dis : Disjoint (P.paid Z W) (P.seen Z W) := by
    apply disjoint_left.mpr
    intro z hz hs
    obtain ⟨hz',i,hi⟩ := mem_filter.mp hz
    obtain ⟨j,hj,g⟩ := (mem_filter.mp hs).2
    have t := (mem_inter.mp hi).1
    have eq : j = i := card_le_one.mp (one z hz') j hj i t
    exact (mem_missing.mp (mem_inter.mp hi).2) (eq ▸ g)
  have no : Disjoint (P.paid Z W ∪ P.seen Z W) (P.marks x y) := by
    apply disjoint_left.mpr
    intro z hz hm
    have someW : (W z).Nonempty := by
      rcases mem_union.mp hz with hp | hs
      · obtain ⟨i,hi⟩ := (mem_filter.mp hp).2
        exact ⟨i,(mem_inter.mp hi).1⟩
      · obtain ⟨i,hi,_⟩ := (mem_filter.mp hs).2
        exact ⟨i,hi⟩
    exact someW.ne_empty (empty z hm)
  have cover : P.paid Z W ∪ P.seen Z W ∪ P.marks x y ⊆ Z :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) sub
  have a := card_le_card cover
  rwa [card_union_of_disjoint no, card_union_of_disjoint dis, marks_card h,
    missing_card_start h.empty hd] at a

end
end V6.Color

