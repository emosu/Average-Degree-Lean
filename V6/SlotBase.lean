import Mathlib.Data.Finset.Card

/-! A uniform form of the four extra bans in Claim 5.1. For a full
preparation R contains its prescribed inside colors and G is empty.
For a single conversion G contains its own inside edge color, if any.
The first conversion of a full preparation always avoids that color. -/
namespace V6.Slot
open Finset
variable {α : Type} [DecidableEq α]

def Offers (A R G : Finset α) (b : ℕ) (f : Finset α → Prop) : Prop :=
  ∀ B : Finset α, B ⊆ A → B.card ≤ 4 → Disjoint B R → Disjoint B G →
    ∃ S, f S ∧ S ⊆ A ∧ S.card ≤ b ∧ Disjoint S B ∧ Disjoint S G

end V6.Slot
