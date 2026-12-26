import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.SDiff

/-! The four single-entry lists and graphs in the fixed range of Claim 8.1. -/
namespace V6.Select
open Finset

variable {α : Type} [DecidableEq α]

structure Flex (N D : Finset α) (E : Finset (Finset α)) : Prop where
  sub : D ⊆ N
  five : 5 ≤ D.card
  edges : ∀ e ∈ E, e ⊆ N ∧ e.card = 2
  many : N.card ≤ E.card
  extra : D.card = 5 → ∃ e ∈ E, ¬ e ⊆ D

end V6.Select
