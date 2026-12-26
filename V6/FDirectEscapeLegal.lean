import V6.FDirectEscapeBase

/-! For a legal choice, failure before the last sweep removes at most
two terminals. The last sweep removes at most one remaining terminal. -/
namespace V6.DCount.Direct
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x w t : V}
    {g d i j c : Fin D} {A O S : Finset (Fin D)} {U : Finset V} {B : V → Finset (Fin D)}

theorem legal_iff {X Y : Type} {W : Finset X} {C : X → Finset Y} {a : X} {b : Y} :
    a ∈ legal W C b ↔ a ∈ W ∧ b ∉ C a := mem_filter

theorem BlockedList.inside_reject (h : BlockedList P x A g d U B)
    (hg : g ∈ A) (hi : i ∈ A.erase g) (ht : t ∈ U) (ok : i ∉ B t) :
    t ∈ bad P x g d i {g,i} := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,bl⟩ := h t ht
  exact h.reject ht (by simp [insert_subset_iff,hg,(mem_erase.mp hi).2])
    (by simp [bl.freeG,ok]) i

theorem BlockedList.middle_reject (h : BlockedList P x A g d U B)
    (hd : d ∈ A) (hj : j ∈ A.erase d) (ht : t ∈ U) (ok : j ∉ B t) :
    t ∈ bad P x g d d {d,j} := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,bl⟩ := h t ht
  exact h.reject ht (by simp [insert_subset_iff,hd,(mem_erase.mp hj).2])
    (by simp [bl.freeD,ok]) d

theorem BlockedList.outer_reject (h : BlockedList P x A g d U B)
    (hi : i ∈ A) (hj : j ∈ A.erase i) (ht : t ∈ legal U B i) (ok : j ∉ B t) :
    t ∈ bad P x g d i {i,j} := by
  obtain ⟨hu,ni⟩ := legal_iff.mp ht
  exact h.reject hu (by simp [insert_subset_iff,hi,(mem_erase.mp hj).2])
    (by simp [ni,ok]) i

theorem BlockedList.inside_final (h : BlockedList P x A g d U B)
    (sub : A ⊆ P.missing x) (hg : g ∈ A) (hd : d ∉ P.missing x)
    (i) (hi : i ∈ A.erase g) : (legal U B i).card ≤ 1 := by
  have p := inside_outside (sub (mem_erase.mp hi).2) hd (mem_erase.mp hi).1 (sub hg)
  refine (card_le_card ?_).trans (hit_one P x d i)
  exact fun _ ht => p (h.inside_reject hg hi (legal_iff.mp ht).1 (legal_iff.mp ht).2)

theorem BlockedList.middle_final (h : BlockedList P x A g d U B)
    (sub : A ⊆ P.missing x) (hg : g ∉ P.missing x) (hd : d ∈ A)
    (j) (hj : j ∈ A.erase d) : (legal (U \ lost P x g d) B j).card ≤ 1 := by
  have p := outside_inside (sub hd) (sub (mem_erase.mp hj).2) hg (mem_erase.mp hj).1
  refine (card_le_card ?_).trans (hit_one (P.sweep x d g) x g j)
  intro t ht
  obtain ⟨ht,ok⟩ := legal_iff.mp ht
  obtain ⟨ht,late⟩ := mem_sdiff.mp ht
  exact (mem_union.mp (p (h.middle_reject hd hj ht ok))).resolve_left late

theorem BlockedList.outer_final (h : BlockedList P x A g d U B)
    (sub : A ⊆ P.missing x) (hg : g ∉ P.missing x) (hd : d ∉ P.missing x)
    (i) (hi : i ∈ A) (j) (hj : j ∈ A.erase i) :
    (legal (legal U B i \ early P x g d i) B j).card ≤ 1 := by
  have p := both_outside (sub hi) (sub (mem_erase.mp hj).2) hg hd (mem_erase.mp hj).1
  refine (card_le_card ?_).trans (hit_one ((P.sweep x i d).sweep x i g) x g j)
  intro t ht
  obtain ⟨ht,ok⟩ := legal_iff.mp ht
  obtain ⟨ht,late⟩ := mem_sdiff.mp ht
  have u := p (h.outer_reject hi hj ht ok)
  have v := (mem_union.mp u).resolve_left (fun eq => late (mem_union_left _ eq))
  exact (mem_union.mp v).resolve_left (fun eq => late (mem_union_right _ eq))

end
end V6.DCount.Direct
