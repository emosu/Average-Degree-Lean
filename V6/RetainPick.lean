import Mathlib.Data.Finset.Max

/-! The priority rule for the two paid edges in a row. -/
namespace V6.Row.Retain
open Finset
variable {D : ℕ} {A S Q : Finset (Fin D)} {a e g : Fin D}

def rank (A : Finset (Fin D)) (a e g : Fin D) : ℕ :=
  if g = a ∨ g = e then 0 else if g ∉ A then 1 else 2

structure First (S A : Finset (Fin D)) (a e : Fin D) (Q : Finset (Fin D)) : Prop where
  sub : Q ⊆ S
  size : Q.card ≤ 2
  full : Q = S ∨ Q.card = 2
  le : ∀ g ∈ S, g ∉ Q → ∀ c ∈ Q, rank A a e c ≤ rank A a e g

theorem first_two (S A : Finset (Fin D)) (a e : Fin D) : ∃ Q, First S A a e Q := by
  by_cases small : S.card ≤ 2
  · exact ⟨S,Subset.refl _,small,.inl rfl,fun _ h n => (n h).elim⟩
  obtain ⟨c,hc,mc⟩ := exists_min_image S (rank A a e) (card_pos.mp (by omega))
  have rem : 0 < (S.erase c).card := by rw [card_erase_of_mem hc]; omega
  obtain ⟨d,hd,md⟩ := exists_min_image (S.erase c) (rank A a e) (card_pos.mp rem)
  obtain ⟨dc,ds⟩ := mem_erase.mp hd
  refine ⟨{c,d}, insert_subset_iff.mpr ⟨hc,singleton_subset_iff.mpr ds⟩,
    card_le_two,.inr (by simp [Ne.symm dc]),?_⟩
  intro g hg ng i hi
  simp only [mem_insert,mem_singleton,not_or] at ng hi
  rcases hi with rfl|rfl
  · exact mc _ hg
  · exact md _ (mem_erase.mpr ⟨ng.1,hg⟩)

theorem First.two (p : First S A a e Q) (hg : g ∈ S) (ng : g ∉ Q) : Q.card = 2 :=
  p.full.resolve_left (fun eq => ng (eq.symm ▸ hg))

theorem First.ordinary (p : First S A a e Q) (hg : g ∈ S) (ng : g ∉ Q) :
    g ≠ a ∧ g ≠ e := by
  apply not_or.mp
  intro spec
  have sub : Q ⊆ {a,e} := by
    intro c hc
    simp only [mem_insert,mem_singleton]
    have h := p.le g hg ng c hc
    by_contra n
    simp [rank,spec,n] at h
    split at h <;> omega
  have eq := eq_of_subset_of_card_le sub ((card_le_two).trans (p.two hg ng).ge)
  apply ng
  rw [eq]
  simpa using spec

theorem First.priority (p : First S A a e Q) (hg : g ∈ S) (ng : g ∉ Q)
    (go : g ∉ A) (c : Fin D) (hc : c ∈ Q) (ci : c ∈ A) : c = a ∨ c = e := by
  have h := p.le g hg ng c hc
  have ord := not_or.mpr (p.ordinary hg ng)
  by_contra n
  simp [rank,n,ci,ord,go] at h

end V6.Row.Retain