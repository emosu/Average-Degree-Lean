import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card

/-! Proper partial edge colorings on a finite vertex set. The underlying graph
of the colored edges is recovered from the ternary relation. -/

namespace V6

structure Color (V : Type) (D : ℕ) where
  edge : V → V → Fin D → Prop
  symm : ∀ {u v c}, edge u v c → edge v u c
  loop : ∀ {u c}, ¬ edge u u c
  det : ∀ {u v w c}, edge u v c → edge u w c → v = w
  uniq : ∀ {u v c d}, edge u v c → edge u v d → c = d

namespace Color

variable {V : Type} {D : ℕ} {P : Color V D} {x y z u v : V} {i j c : Fin D}

def sees (P : Color V D) (u : V) (c : Fin D) : Prop := ∃ v, P.edge u v c
def miss (P : Color V D) (u : V) (c : Fin D) : Prop := ¬ P.sees u c
def adj (P : Color V D) (u v : V) : Prop := ∃ c, P.edge u v c
def aug (P : Color V D) (x y u v : V) : Prop :=
  P.adj u v ∨ u = x ∧ v = y ∨ v = x ∧ u = y
def blocked (P : Color V D) (x y : V) : Prop :=
  ∀ Q : Color V D, (∀ u v, Q.adj u v ↔ P.aug x y u v) → False

def pair (P : Color V D) (i j : Fin D) (u v : V) : Prop :=
  P.edge u v i ∨ P.edge u v j

def link (P : Color V D) (i j : Fin D) (u v : V) : Prop :=
  Relation.ReflTransGen (P.pair i j) u v

theorem adj_symm : P.adj u v → P.adj v u := by
  rintro ⟨a, h⟩
  exact ⟨a, P.symm h⟩

theorem adj_ne (h : P.adj u v) : u ≠ v := by
  rintro rfl
  exact P.loop h.choose_spec

end Color
end V6
namespace V6.Color

variable {V : Type} {D : ℕ} {P : Color V D} {x y z u v : V} {i j c : Fin D}

/-- Insert the blank with a common missing color. -/
def fill (hne : x ≠ y) (hn : ¬ P.adj x y) (hi : P.miss x i) (hj : P.miss y i) :
    Color V D where
  edge u v c := P.edge u v c ∨ (u = x ∧ v = y ∨ v = x ∧ u = y) ∧ c = i
  symm := by
    rintro u v c (h | ⟨h, hc⟩)
    · exact .inl (P.symm h)
    · exact .inr ⟨h.symm, hc⟩
  loop := by
    rintro u c (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hc⟩)
    · exact P.loop h
    all_goals exact hne rfl
  det := by
    rintro u v w c (h | ⟨h, rfl⟩) (g | ⟨g, hc⟩)
    · exact P.det h g
    · subst c
      rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hi ⟨v, h⟩).elim
      · exact (hj ⟨v, h⟩).elim
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hi ⟨w, g⟩).elim
      · exact (hj ⟨w, g⟩).elim
    · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases g with ⟨g₁, g₂⟩ | ⟨g₁, g₂⟩ <;> subst_vars <;> rfl
  uniq := by
    rintro u v c d (h | ⟨h, hc⟩) (g | ⟨g, hd⟩)
    · exact P.uniq h g
    · rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hn ⟨_, h⟩).elim
      · exact (hn ⟨_, P.symm h⟩).elim
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hn ⟨_, g⟩).elim
      · exact (hn ⟨_, P.symm g⟩).elim
    · exact hc.trans hd.symm

theorem fill_adj (hne : x ≠ y) (hn : ¬ P.adj x y) (hi : P.miss x i) (hj : P.miss y i) :
    (fill hne hn hi hj).adj u v ↔ P.aug x y u v := by
  constructor
  · rintro ⟨c, h | ⟨h, _⟩⟩
    · exact .inl ⟨c, h⟩
    · exact .inr h
  · rintro (⟨c, h⟩ | h)
    · exact ⟨c, .inl h⟩
    · exact ⟨i, .inr ⟨h, rfl⟩⟩

theorem blocked.disj (h : P.blocked x y) (hne : x ≠ y) (hn : ¬ P.adj x y)
    (hi : P.miss x i) (hj : P.miss y i) : False :=
  h (fill hne hn hi hj) (fun _ _ => fill_adj hne hn hi hj)

end V6.Color
