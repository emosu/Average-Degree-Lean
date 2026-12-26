import V6.LossGraph
import V6.FanLink
import V6.FanDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace V6.Color
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {x y z v : V} {i a η ξ : Fin D} {F : Finset (Fin D)}

/-- The outside colors other than the fixed color η. -/
def outside (P : Color V D) (x : V) (η : Fin D) : Finset (Fin D) :=
  univ.filter fun c => ¬ P.miss x c ∧ c ≠ η

/-- At most two sweeps with one inside label and at most one extra
outside label. Neither sweep may touch the forbidden colors or a. -/
def Free (P : Color V D) (x z : V) (a η : Fin D) (F : Finset (Fin D)) : Prop :=
  P.miss z η ∨ ∃ i, P.miss x i ∧ i ≠ a ∧ i ∉ F ∧
    ∃ b, ¬ P.miss x b ∧ b ≠ a ∧ b ∉ F ∧
    ((P.sweep x i b).miss z η ∨
     ∃ c, (c = b ∨ c = η) ∧ c ≠ a ∧ c ∉ F ∧ ((P.sweep x i b).sweep x i c).miss z η)

theorem mark_locked (h : Blank P x y) (he : P.edge y z a) (ha : P.miss x a)
    (hη : P.miss y η) : ¬ Free P x z a η F := by
  have base {Q : Color V D} (b : Blank Q x y) (e : Q.edge y z a)
      (ma : Q.miss x a) (my : Q.miss y η) : ¬ Q.miss z η :=
    fun m => (reach_start.extend ma e).no_common b.block b.ne b.empty m my
  rintro (hm | ⟨i, hi, hia, _, b, _, hba, _, hm⟩)
  · exact base h he ha hη hm
  have h' : Blank (P.sweep x i b) x y := h.transfer fun _ _ => sweep_adj
  have he' : (P.sweep x i b).edge y z a := (sweep_fixed hia.symm hba.symm).mpr he
  have ha' : (P.sweep x i b).miss x a := sweep_at_x.mpr ha
  have hη' : (P.sweep x i b).miss y η := (sweep_at_y h.block h.ne h.empty hi).mpr hη
  rcases hm with hm | ⟨c,_,hc,_,hm⟩
  · exact base h' he' ha' hη' hm
  exact base (h'.transfer (Q := (P.sweep x i b).sweep x i c) (fun _ _ => sweep_adj))
    ((sweep_fixed hia.symm hc.symm).mpr he') (sweep_at_x.mpr ha')
    ((sweep_at_y h'.block h'.ne h'.empty (sweep_at_x.mpr hi)).mpr hη') hm

variable [Fintype V]

theorem free_one (h : Blank P x y) (hz : z ≠ x) (hzy : z ≠ y)
    (hi : P.miss x i) (hη : P.miss y η) (m : P.miss z i) :
    (P.sweep x i η).miss z η := by
  apply (off_path _).1.mpr m
  intro hl
  have ne : i ≠ η := by
    rintro rfl
    exact h.block.disj h.ne h.empty hi hη
  have he := h.block.linked h.ne h.empty hi hη
  exact hzy ((third ne h.ne (.inl hi) (.inr hη) (.inl m) he hl).resolve_left hz)

/-- Lemma 2.3. At a mark even the restriction F = ∅ is unnecessary.
At a nonmark we only need that the specified short recoloring is impossible. -/
theorem failure (h : Blank P x y) (he : P.edge y z a)
    (hη : P.miss y η) (hF : η ∉ F)
    (hyp : P.miss x a ∨ ¬ P.Free x z a η F) :
    P.sees z η ∧ ∀ ξ, P.miss z ξ → ξ ∉ F →
      ξ ∈ P.outside x η ∧ ∀ i, P.miss x i → i ∉ F → i ≠ a → P.record x i ξ = some z := by
  have no : ¬ P.Free x z a η F := hyp.elim (fun ha => mark_locked h he ha hη) id
  have hz : z ≠ x := by rintro rfl; exact h.empty ⟨_,P.symm he⟩
  have hzy : z ≠ y := (adj_ne (P := P) ⟨_,he⟩).symm
  have hs : P.sees z η := by
    by_contra hn
    exact no (Or.inl hn)
  have hea : η ≠ a := by rintro rfl; exact hη ⟨_,he⟩
  refine ⟨hs,?_⟩
  intro ξ hm hξ
  have hxa : ξ ≠ a := by rintro rfl; exact hm ⟨_,P.symm he⟩
  have hout : ¬ P.miss x ξ := by
    intro mi
    exact no (.inr ⟨ξ,mi,hxa,hξ,η,(fun t => h.block.disj h.ne h.empty t hη),hea,hF,
      .inl (free_one h hz hzy mi hη hm)⟩)
  refine ⟨mem_filter.mpr ⟨mem_univ _,hout,fun e => hm (e.symm ▸ hs)⟩,?_⟩
  intro i hi hfi hia
  apply record_of hi hout hz _ hm
  by_contra hu
  have h' : Blank (P.sweep x i ξ) x y := h.transfer fun _ _ => sweep_adj
  have hm' := (off_path hu).2.mpr hm
  have my' : (P.sweep x i ξ).miss y η := (sweep_at_y h.block h.ne h.empty hi).mpr hη
  exact no (.inr ⟨i,hi,hia,hfi,ξ,hout,hxa,hξ,
    .inr ⟨η,Or.inr rfl,hea,hF,free_one h' hz hzy (sweep_at_x.mpr hi) my' hm'⟩⟩)

def marks (P : Color V D) (x y : V) : Finset V :=
  univ.filter fun z => ∃ a, P.miss x a ∧ P.edge y z a

/-- The sum bound holds for every number of marks. -/
theorem marks_bound (h : Blank P x y) (hη : P.miss y η) :
    ∑ z ∈ P.marks x y, (D - P.deg x y z) ≤ (P.outside x η).card := by
  have hr {z} (hz : z ∈ P.marks x y) : P.reach x y z := by
    obtain ⟨a,ha,e⟩ := (mem_filter.mp hz).2
    exact reach_start.extend ha e
  have dis : Set.PairwiseDisjoint (↑(P.marks x y) : Set V) P.missing := by
    intro z hz w hw ne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact ne ((hr hz).same (hr hw) h.block h.ne h.empty (mem_missing.mp hi) (mem_missing.mp hj) hη)
  calc
    _ = ∑ z ∈ P.marks x y, (P.missing z).card := by
      apply sum_congr rfl
      intro z hz
      obtain ⟨a,ha,e⟩ := (mem_filter.mp hz).2
      exact (missing_card_other (by rintro rfl; exact h.empty ⟨_,P.symm e⟩) ((hr hz).ne h.ne)).symm
    _ = ((P.marks x y).biUnion P.missing).card := (card_biUnion dis).symm
    _ ≤ _ := by
      apply card_le_card
      intro c hc
      obtain ⟨z,hz,hc⟩ := mem_biUnion.mp hc
      obtain ⟨a,ha,e⟩ := (mem_filter.mp hz).2
      have F : η ∉ (∅ : Finset (Fin D)) := (by simp)
      exact ((failure h e hη F (Or.inl ha)).2 c (mem_missing.mp hc) ((by simp))).1

end
end V6.Color
