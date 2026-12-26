import V6.FanBounds

/-! A direct local bound from the fan lemma, independent of the paper's
choice of parameters. Send the amount `sent m` evenly to all neighbors
and keep the remainder. The two breakpoints allow D up to 30.
Only the closed one-neighborhood of the starting set is needed. -/
namespace V6.Graph
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V}

namespace FanRange

def sent (m : ℕ) : ℝ :=
  if m ≤ 18 then max ((m : ℝ) - 10) 0 else (m : ℝ) - 45/4

def kept (m : ℕ) : ℝ := (m : ℝ) - sent m

theorem sent_nonneg (m : ℕ) : 0 ≤ sent m := by
  unfold sent
  split
  · exact le_max_right _ _
  · rename_i h
    have hm : (19 : ℝ) ≤ m := by exact_mod_cast (show 19 ≤ m by omega)
    linarith

theorem kept_nonneg (m : ℕ) : 0 ≤ kept m := by
  unfold kept sent
  split
  · exact sub_nonneg.mpr (max_le (by linarith) (Nat.cast_nonneg _))
  · linarith

theorem kept_lt (m : ℕ) : kept m < 23 / 2 := by
  unfold kept sent
  split
  · linarith [le_max_left ((m : ℝ) - 10) 0]
  · linarith

private theorem at_small_flow (A d q k : ℝ) (hk : k ≤ q) (hk' : k ≤ 10)
    (ha : 0 ≤ A) (had : A ≤ d) :
    k*d + (d-q-1)*A ≤ 10*d + (d-11)*A := by
  linarith only [mul_nonneg (sub_nonneg.mpr hk) ha,
    mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr had)]

private theorem at_large_flow (A d q k : ℝ) (hk : k ≤ q) (hq : 0 ≤ q)
    (hd : 0 < d) (had : d ≤ A) : k*d + (d-q-1)*A ≤ (d-1)*A := by
  linarith only [mul_nonneg (sub_nonneg.mpr hk) hd.le,
    mul_nonneg hq (sub_nonneg.mpr had)]

/-- Real-variable bounds. The minimum of d² - (59/2)d + 220 is 39/16.
The minimum of d² - (33/4)d + 75/4 is 111/64. -/
private theorem local_charge (m q : ℕ) (d : ℝ) (hd : 1 ≤ d)
    (hD : d + (m : ℝ) ≤ 30) (hs : q + 2 ≤ d) :
    kept q + (d - q - 1) * (sent m / d) < 23 / 2 := by
  have hp : 0 < d := by linarith
  have ha := sent_nonneg m
  by_cases hz : m ≤ 10
  · have z : sent m = 0 := by
      have hm : (m : ℝ) ≤ 10 := by exact_mod_cast hz
      rw [sent, if_pos (show m ≤ 18 by omega), max_eq_right (sub_nonpos.mpr hm)]
    rw [z, zero_div, mul_zero, add_zero]
    exact kept_lt q
  have h11 : (11 : ℝ) ≤ m := by exact_mod_cast (show 11 ≤ m by omega)
  have hq : (q : ℝ) ≤ 18 := by linarith
  have hk : kept q ≤ q := sub_le_self _ (sent_nonneg q)
  have hk' : kept q ≤ 10 := by
    rw [kept, sent, if_pos (show q ≤ 18 by exact_mod_cast hq)]
    linarith [le_max_left ((q : ℝ) - 10) 0]
  apply (mul_lt_mul_iff_of_pos_right hp).mp
  rw [add_mul, mul_assoc (d - q - 1), div_mul_cancel₀ _ hp.ne']
  by_cases had : sent m ≤ d
  · refine lt_of_le_of_lt (at_small_flow _ _ _ _ hk hk' ha had) ?_
    by_cases h : d ≤ 11
    · linarith only [hp, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha]
    have hu : sent m ≤ 20 - d := by
      rw [sent]
      split
      · exact max_le (by linarith) (by linarith)
      · linarith
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (le_of_not_ge h)),
      sq_nonneg (d - 59 / 4)]
  · refine lt_of_le_of_lt
      (at_large_flow _ _ _ _ hk (Nat.cast_nonneg q) hp (le_of_not_ge had)) ?_
    by_cases h : m ≤ 18
    · have hm : (m : ℝ) ≤ 18 := by exact_mod_cast h
      have hu : sent m ≤ 8 := by rw [sent, if_pos h]; exact max_le (by linarith) (by norm_num)
      linarith only [hd, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hd)]
    · have hu : sent m ≤ 75 / 4 - d := by rw [sent, if_neg h]; linarith
      linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hd), sq_nonneg (d - 33 / 8)]

end FanRange
end
end V6.Graph
namespace V6.Graph

open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V}

namespace FanRange

def flow (G : Graph V) (D : ℕ) (x : V) : ℝ := sent (G.p D x) / G.deg x

theorem flow_nonneg (G : Graph V) (D : ℕ) (x : V) : 0 ≤ flow G D x :=
  div_nonneg (sent_nonneg _) (Nat.cast_nonneg _)

theorem charge (h : G.Critical D) (hD : D ≤ 30) (y : V) :
    kept (G.p D y) + ∑ v ∈ G.N y, flow G D v < 23 / 2 := by
  have he : ∀ v, G.deg v = D → flow G D v = 0 := by
    intro v hv
    simp only [flow, p, hv, Nat.sub_self, sent]
    norm_num
  obtain ⟨x,e,hx⟩ := h.max_neighbor _ (flow_nonneg G D) he y
  have dx : (1 : ℝ) ≤ G.deg x := by
    exact_mod_cast (show 1 ≤ G.deg x from h.deg_pos x)
  have px : (G.deg x : ℝ) + G.p D x ≤ 30 := by
    have := h.cap x
    exact_mod_cast (show G.deg x + G.p D x ≤ 30 by unfold p; omega)
  have py : (G.p D y : ℝ) + 2 ≤ G.deg x := by exact_mod_cast h.val_degree (G.symm e)
  have eq : (G.deg y : ℝ) - G.p D x = (G.deg x : ℝ) - G.p D y := by
    rw [p, p, Nat.cast_sub (h.cap x), Nat.cast_sub (h.cap y)]
    ring
  refine lt_of_le_of_lt (add_le_add_left hx _) ?_
  rw [eq]
  exact local_charge _ _ _ dx px py

theorem send (h : G.Critical D) (x : V) :
    (G.p D x : ℝ) = kept (G.p D x) + (G.deg x : ℝ) * flow G D x := by
  have hx : (0 : ℝ) < G.deg x := by exact_mod_cast h.deg_pos x
  rw [kept, flow, mul_div_cancel₀ _ hx.ne', sub_add_cancel]

/-- Double count directed incidences between U and a set containing its
neighbors. The inequality permits nonnegative extra terms at either end. -/
theorem push {U B : Finset V} (hB : ∀ x ∈ U, G.N x ⊆ B)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ U, (G.deg x : ℝ) * f x ≤ ∑ y ∈ B, ∑ x ∈ G.N y, f x := by
  calc
    _ = ∑ x ∈ U, ∑ y ∈ B, if G.adj y x then f x else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter]
      have eq : B.filter (fun y => G.adj y x) = G.N x := by
        ext y
        rw [mem_filter, mem_N]
        exact ⟨fun h => G.symm h.2, fun e => ⟨hB x hx (mem_N.mpr e), G.symm e⟩⟩
      rw [eq, sum_const, nsmul_eq_mul, deg]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro y _
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun x hx => mem_N.mpr (mem_filter.mp hx).2
      · exact fun x _ _ => hf x

theorem in_range (h : G.Critical D) (hD : D ≤ 30) {U B : Finset V}
    (hu : U.Nonempty) (us : U ⊆ B) (hB : ∀ x ∈ U, G.N x ⊆ B) :
    2 * ∑ x ∈ U, G.p D x < 23 * B.card := by
  have H : ∑ x ∈ U, (G.p D x : ℝ) < (B.card : ℝ) * (23 / 2) := by
    calc
      _ = ∑ x ∈ U, (kept (G.p D x) + (G.deg x : ℝ) * flow G D x) :=
        sum_congr rfl (fun x _ => send h x)
      _ ≤ ∑ y ∈ B, (kept (G.p D y) + ∑ x ∈ G.N y, flow G D x) := by
        rw [sum_add_distrib, sum_add_distrib]
        exact add_le_add (sum_le_sum_of_subset_of_nonneg us (fun _ _ _ => kept_nonneg _))
          (push hB _ (flow_nonneg G D))
      _ < ∑ _y ∈ B, (23 / 2 : ℝ) :=
        sum_lt_sum_of_nonempty (hu.mono us) (fun y _ => charge h hD y)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have R : 2 * ∑ x ∈ U, (G.p D x : ℝ) < 23 * (B.card : ℝ) := by linarith only [H]
  exact_mod_cast R

end FanRange

/-- Theorem 1 for D at most 30, with B1 in place of B2. -/
theorem Critical.uniform_ball1_30 (h : G.Critical D) (hD : D ≤ 30) {U : Finset V}
    (hu : U.Nonempty) :
    2 * ∑ x ∈ U, G.p D x < 23 * (G.ball1 U).card := by
  refine FanRange.in_range h hD hu subset_union_left ?_
  intro x hx y hy
  exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨x, hx, hy⟩))

/-- The strict bound for B2 follows by inclusion. -/
theorem Critical.uniform_30 (h : G.Critical D) (hD : D ≤ 30) {U : Finset V}
    (hu : U.Nonempty) :
    2 * ∑ x ∈ U, G.p D x < 23 * (G.ball2 U).card := by
  have ss : G.ball1 U ⊆ G.ball2 U := subset_union_left
  exact lt_of_lt_of_le (h.uniform_ball1_30 hD hu) (Nat.mul_le_mul_left _ (card_le_card ss))

end
end V6.Graph

