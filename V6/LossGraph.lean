import V6.Sweep
import V6.LossModel

namespace V6.Color
open Relation
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {x y t : V} {i j : Fin D}

theorem exclusive (hn : t ≠ x) (hl : P.link i j x t)
    (hi : P.miss t i) (hj : P.miss t j) : False := by
  cases hl with
  | refl => exact hn rfl
  | tail _ h =>
    rcases pair_symm h with h | h
    · exact hi ⟨_,h⟩
    · exact hj ⟨_,h⟩

/-- An endpoint is defined by connectivity and a missing color.
The root itself is never counted as a terminal. -/
def tip (P : Color V D) (x : V) (i j : Fin D) (t : V) : Prop :=
  t ≠ x ∧ P.link i j x t ∧ (P.miss t i ∨ P.miss t j)

def endpoint (P : Color V D) (x : V) (i j : Fin D) : Option V :=
  if h : ∃ t, P.tip x i j t then some (Classical.choose h) else none

def record (P : Color V D) (x : V) (i j : Fin D) : Option V :=
  (P.endpoint x i j).filter (fun t => decide (P.miss t j))

theorem endpoint_spec (h : P.endpoint x i j = some t) : P.tip x i j t := by
  unfold endpoint at h
  split at h
  · rename_i he
    exact (Option.some.inj h) ▸ Classical.choose_spec he
  · contradiction

theorem record_spec (h : P.record x i j = some t) :
    t ≠ x ∧ P.link i j x t ∧ P.miss t j := by
  unfold record at h
  cases he : P.endpoint x i j with
  | none => simp [he] at h
  | some v =>
    simp [he] at h
    obtain ⟨rfl, hm⟩ := h
    exact ⟨(endpoint_spec he).1,(endpoint_spec he).2.1,hm⟩

theorem off_path (hl : ¬ P.link i j x t) :
    ((P.sweep x i j).miss t j ↔ P.miss t i) ∧ ((P.sweep x i j).miss t i ↔ P.miss t j) := by
  simp [sweep_miss, hl]

variable [Fintype V]

theorem endpoint_of (hi : P.miss x i) (hj : ¬ P.miss x j) (ht : P.tip x i j t) :
    P.endpoint x i j = some t := by
  have h : ∃ u, P.tip x i j u := ⟨t,ht⟩
  have H := Classical.choose_spec h
  have hne : i ≠ j := fun eq => hj (eq ▸ hi)
  have hu := third hne (Ne.symm ht.1) (Or.inl hi) ht.2.2 H.2.2 ht.2.1 H.2.1
  unfold endpoint
  rw [dif_pos h, hu.resolve_left H.1]

theorem record_of (hi : P.miss x i) (hj : ¬ P.miss x j)
    (hn : t ≠ x) (hl : P.link i j x t) (hm : P.miss t j) : P.record x i j = some t := by
  simp [record, endpoint_of hi hj ⟨hn,hl,Or.inr hm⟩, hm]

/-- The concrete sweep permutation and loss rules on the finite space of
proper colorings with the prescribed missing sets of the blank. -/
def experiment (h : Blank P x y) (I : Type) (label : I → Fin D)
    (hin : ∀ i, P.miss x (label i)) (hj : ¬ P.miss x j) : Loss.Sweep (Space P x y) I V where
  sw i := perm h (hin i) j
  endPt Q i := Q.val.endpoint x (label i) j
  a Q i := Q.val.record x (label i) j
  mi Q i t := t ≠ x ∧ Q.val.miss t (label i)
  mo Q t := t ≠ x ∧ Q.val.miss t j
  first := by
    rintro Q i t ⟨hn, hi⟩ ha
    have hl : Q.val.link (label i) j x t := by
      by_contra he
      exact ha ⟨hn, (off_path he).1.mpr hi⟩
    have hm : ¬ Q.val.miss t j := exclusive hn hl hi
    have he := endpoint_of ((Q.property.2.1 _).mpr (hin i))
      (mt (Q.property.2.1 _).mp hj) ⟨hn,hl,Or.inl hi⟩
    exact ⟨he, by simp [record, he, hm]⟩
  second := by
    rintro Q i t ⟨hn, hm⟩ ha
    apply record_of ((Q.property.2.1 _).mpr (hin i)) (mt (Q.property.2.1 _).mp hj) hn _ hm
    by_contra he
    exact ha ⟨hn, (off_path he).2.mpr hm⟩
  off := by
    rintro Q i t ⟨hn, hi⟩ _ ha
    change (Q.val.sweep x (label i) j).record x (label i) j = some t at ha
    obtain ⟨_,hl,hm⟩ := record_spec ha
    have hl' := sweep_link.mp hl
    rw [sweep_miss, if_neg (not_not.mpr hl')] at hm
    exact exclusive hn hl' hi hm

end
end V6.Color
