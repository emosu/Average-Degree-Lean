import V6.FanCharge
import V6.FanRange

/-! Local total deficiency at maximum degree up to 35. -/
namespace V6.Graph
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V}

namespace FanRates

theorem Range35.sum (H : Range35 G D) (U : Finset V) :
    100 * ∑ x ∈ U, G.p D x ≤ 1149 * (G.ball1 U).card := by
  let B := G.ball1 U
  let recv (y : V) := ∑ x ∈ U, if G.adj x y then charge G D x y else 0
  have a : ∑ x ∈ U, cost (G.deg x) ≤ ∑ y ∈ B, recv y := by
    unfold recv
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    rw [← sum_filter]
    have eq : B.filter (G.adj x) = G.N x := by
      ext y
      rw [mem_filter, mem_N]
      exact ⟨And.right, fun e => ⟨mem_union.mpr (.inr
        (mem_biUnion.mpr ⟨x,hx,mem_N.mpr e⟩)),e⟩⟩
    rw [eq]
    exact H.sent x
  have loc (y : V) :
      (if y ∈ U then 100 * G.p D y else 0) + recv y ≤
        1149 + (if y ∈ U then cost (G.deg y) else 0) := by
    have b : recv y ≤ ∑ x ∈ G.N y, charge G D x y := by
      unfold recv
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun x hx => mem_N.mpr (G.symm (mem_filter.mp hx).2)
      · exact fun _ _ _ => Nat.zero_le _
    by_cases h : y ∈ U
    · rw [if_pos h,if_pos h]
      exact (Nat.add_le_add_left b _).trans (H.received y).2
    · rw [if_neg h,if_neg h,zero_add,add_zero]
      exact b.trans (H.received y).1
  have s := sum_le_sum (s := B) (fun y _ => loc y)
  have sub : U ⊆ B := subset_union_left
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_ite_mem,
      sum_ite_mem, inter_eq_right.mpr sub, ← Finset.mul_sum, Nat.mul_comm B.card] at s
  change _ ≤ 1149 * B.card
  omega

end FanRates

/-- The first range in the manuscript, proved directly without any
external adjacency theorem. -/
theorem Critical.uniform_ball1_35 (h : G.Critical D) (hD : D ≤ 35) (hu : U.Nonempty) :
    2 * ∑ x ∈ U, G.p D x < 23 * (G.ball1 U).card := by
  by_cases h' : D ≤ 30
  · exact h.uniform_ball1_30 h' hu
  have b : FanRates.Range35 G D := ⟨h, by omega, hD⟩
  have s := b.sum U
  have d := card_pos.mpr (hu.mono (show U ⊆ G.ball1 U from subset_union_left))
  omega

theorem Critical.uniform_35 (h : G.Critical D) (hD : D ≤ 35) (hu : U.Nonempty) :
    2 * ∑ x ∈ U, G.p D x < 23 * (G.ball2 U).card :=
  lt_of_lt_of_le (h.uniform_ball1_35 hD hu)
    (Nat.mul_le_mul_left _ (card_le_card (show G.ball1 U ⊆ G.ball2 U from subset_union_left)))

end
end V6.Graph
