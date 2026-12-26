import V6.Color
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! Degrees are taken before deletion of the blank. -/
namespace V6.Color
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {D : ℕ} {P : Color V D} {x y v : V} {i : Fin D}

def missing (P : Color V D) (v : V) : Finset (Fin D) := univ.filter (P.miss v)

theorem mem_missing : i ∈ P.missing v ↔ P.miss v i := by
  simp only [missing, mem_filter, mem_univ, true_and]

variable [Fintype V]

def deg (P : Color V D) (x y v : V) : ℕ := (univ.filter (P.aug x y v)).card

theorem missing_card (P : Color V D) (v : V) :
    (P.missing v).card = D - (univ.filter (P.adj v)).card := by
  have hb : (univ.filter (P.adj v)).card = (univ.filter (P.sees v)).card := by
    have e : ∀ w ∈ univ.filter (P.adj v), ∃ i, P.edge v w i :=
      fun _ hw => (mem_filter.mp hw).2
    apply card_bij (fun w hw => (e w hw).choose)
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _, w, (e w hw).choose_spec⟩
    · intro w hw z hz h
      have f := (e w hw).choose_spec
      rw [h] at f
      exact P.det f (e z hz).choose_spec
    · intro i hi
      obtain ⟨w, hw⟩ := (mem_filter.mp hi).2
      have h : w ∈ univ.filter (P.adj v) := mem_filter.mpr ⟨mem_univ _, i, hw⟩
      exact ⟨w, h, P.uniq (e w h).choose_spec hw⟩
  have co : P.missing v = (univ.filter (P.sees v))ᶜ := by
    ext
    simp [missing, miss]
  rw [co, card_compl, Fintype.card_fin, hb]

theorem missing_card_other (hx : v ≠ x) (hy : v ≠ y) :
    (P.missing v).card = D - P.deg x y v := by
  rw [missing_card, deg]
  have hs : univ.filter (P.aug x y v) = univ.filter (P.adj v) := by
    ext w
    simp [aug, hx, hy]
  rw [hs]

theorem deg_start (hb : ¬P.adj x y) :
    P.deg x y x = (univ.filter (P.adj x)).card + 1 := by
  have hs : univ.filter (P.aug x y x) = insert y (univ.filter (P.adj x)) := by
    ext w
    simp only [mem_insert, mem_filter, mem_univ, true_and]
    unfold aug
    constructor
    · rintro (h | ⟨_, h⟩ | ⟨h, h'⟩)
      · exact .inr h
      · exact .inl h
      · exact .inl (h.trans h')
    · rintro (h | h)
      · exact .inr (.inl ⟨rfl, h⟩)
      · exact .inl h
  rw [deg, hs, card_insert_of_not_mem (by simpa using hb)]

theorem deg_end (hb : ¬P.adj x y) :
    P.deg x y y = (univ.filter (P.adj y)).card + 1 := by
  have hs : univ.filter (P.aug x y y) = insert x (univ.filter (P.adj y)) := by
    ext w
    simp only [mem_insert, mem_filter, mem_univ, true_and]
    unfold aug
    constructor
    · rintro (h | ⟨h, h'⟩ | ⟨h, _⟩)
      · exact .inr h
      · exact .inl (h'.trans h)
      · exact .inl h
    · rintro (h | h)
      · exact .inr (.inr ⟨h, rfl⟩)
      · exact .inl h
  rw [deg, hs, card_insert_of_not_mem]
  exact fun h => hb (adj_symm (mem_filter.mp h).2)

theorem missing_card_start (hb : ¬P.adj x y) (hd : P.deg x y x ≤ D) :
    (P.missing x).card = D - P.deg x y x + 1 := by
  rw [missing_card, deg_start hb]
  rw [deg_start hb] at hd
  omega

theorem missing_card_end (hb : ¬P.adj x y) (hd : P.deg x y y ≤ D) :
    (P.missing y).card = D - P.deg x y y + 1 := by
  rw [missing_card, deg_end hb]
  rw [deg_end hb] at hd
  omega

theorem exists_miss_end (hb : ¬P.adj x y) (hd : P.deg x y y ≤ D) :
    ∃ i, P.miss y i := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (P.missing y).card by
    rw [missing_card_end hb hd]
    exact Nat.succ_pos _)
  exact ⟨i, mem_missing.mp hi⟩

end
end V6.Color

