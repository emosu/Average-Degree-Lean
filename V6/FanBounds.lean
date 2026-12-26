import V6.Graph
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Neighbor bounds derived from criticality. -/
namespace V6.Graph
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {x y : V}

theorem Critical.val_degree (h : G.Critical D) (e : G.adj x y) :
    G.p D x + 2 ≤ G.deg y := by
  let F := (G.N y).filter (fun v => v ≠ x ∧ G.deg v = D)
  have sub : insert x F ⊆ G.N y := by
    apply insert_subset
    · exact mem_N.mpr (G.symm e)
    · exact filter_subset _ _
  have nx : x ∉ F := by simp [F]
  have a := card_le_card sub
  rw [card_insert_of_not_mem nx] at a
  exact (Nat.succ_le_succ (h.val e)).trans a

theorem Critical.deg_pos (h : G.Critical D) (x : V) : 0 < G.deg x := by
  obtain ⟨y, hy⟩ := h.neighbor x
  exact card_pos.mpr ⟨y, mem_N.mpr hy⟩

/-- Reduce an arbitrary sum of nonnegative weights that vanish at full-degree
vertices to the weight at one neighbor. -/
theorem Critical.max_neighbor (h : G.Critical D) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v)
    (hzero : ∀ v, G.deg v = D → f v = 0) (y : V) :
    ∃ x, G.adj x y ∧ ∑ v ∈ G.N y, f v ≤ ((G.deg y : ℝ) - G.p D x - 1) * f x := by
  obtain ⟨x, hx, hm⟩ := exists_max_image (G.N y) f (card_pos.mp (h.deg_pos y))
  have e := G.symm (mem_N.mp hx)
  refine ⟨x, e, ?_⟩
  let F := (G.N y).filter (fun v => v ≠ x ∧ G.deg v = D)
  have hF : F ⊆ G.N y := filter_subset _ _
  have z : ∑ v ∈ F, f v = 0 := sum_eq_zero (fun v hv => hzero v (mem_filter.mp hv).2.2)
  rw [← sum_sdiff hF, z, add_zero]
  have s := sum_le_card_nsmul (G.N y \ F) f (f x)
    (fun v hv => hm v (mem_sdiff.mp hv).1)
  rw [nsmul_eq_mul] at s
  refine s.trans (mul_le_mul_of_nonneg_right ?_ (hf x))
  have n : (G.N y \ F).card + (G.p D x + 1) ≤ G.deg y :=
    (Nat.add_le_add_left (h.val e) _).trans (card_sdiff_add_card_eq_card hF).le
  have n' := Nat.cast_le (α := ℝ) |>.mpr n
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at n'
  linarith only [n']

/-- V6, equation (2.1), with the positive part written as max. -/
theorem Critical.eq21 (h : G.Critical D) (w : V) (a : ℝ) (ha : 0 ≤ a) :
    ∑ v ∈ G.N w, max ((G.p D v : ℝ) - a) 0 ≤
      1 / 4 * (max ((G.deg w : ℝ) - 1 - a) 0)^2 := by
  obtain ⟨x, _, hx⟩ := h.max_neighbor (fun v => max ((G.p D v : ℝ) - a) 0)
    (fun _ => le_max_right _ _) (fun v hv => by simp [p, hv, max_eq_right, ha]) w
  refine hx.trans ?_
  by_cases b : (G.p D x : ℝ) ≤ a
  · rw [max_eq_right (sub_nonpos.mpr b), mul_zero]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge b))]
  have h1 := le_max_left ((G.deg w : ℝ) - 1 - a) 0
  have h2 := sub_nonneg.mpr (le_of_not_ge b)
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  linarith only [h3, sq_nonneg (max ((G.deg w : ℝ) - 1 - a) 0 - 2 * (G.p D x - a))]

end
end V6.Graph
