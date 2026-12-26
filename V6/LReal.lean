import V6.LRealBase
import V6.L10
import V6.L01
import V6.LJ
import V6.LIEnds

/-! Pointwise inequalities on the full coloring space, after normalizing
the counts of all four types and the two exceptional sets. -/
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y t : V} {e : Fin D}

local notation "r₀" => ((G.deg x:ℝ)/D)
local notation "v₀" => ((G.deg t:ℝ)/D)
local notation "τ₀" => (LowCoef.tau D r₀ v₀)
local notation "u₀" => (LowCoef.U r₀ v₀)
local notation "w₀" => (LowCoef.W D r₀ v₀)
local notation "κ" => (D-G.deg x-G.deg t : ℕ)
local notation "avg" => (avgN P x y)

private theorem AtT.scale (h : AtT G P x y e t) {n m : ℕ} (s : κ*n ≤ m) :
    avg n ≤ τ₀*avg m := by
  have z := mul_le_mul_of_nonneg_left (avgN_mono P x y s) (h.ranges.taupos h.big).le
  rw [avgN_mul,← mul_assoc,h.tauk,one_mul] at z
  exact z

private theorem AtT.scale10 (h : AtT G P x y e t) {n m k : ℕ}
    (s : κ*n ≤ m*(G.deg x-2) + k*(D-G.deg x+1)) :
    avg n ≤ w₀*avg m + (u₀+τ₀)*avg k := by
  rw [Nat.mul_comm m,Nat.mul_comm k] at s
  have z := h.scale s
  rw [avgN_add,avgN_mul,avgN_mul,mul_add,← mul_assoc,← mul_assoc,h.wcast,h.fcast] at z
  exact z

theorem AtT.i_bound (h : AtT G P x y e t) :
    avg (Iset P x y e t).card ≤ avg (Eset P x y e t).card + w₀*avg (N11 P x y e t).card +
      (u₀+τ₀)*avg (Cset P x y e t).card := by
  have sub : Imset P x y e t ⊆ N10 P x y e t := filter_subset _ _
  have z := avgN_mono P x y (lowI h)
  rw [avgN_add] at z
  have q := avgN_mono P x y (card_le_card sub)
  exact z.trans (by rw [add_assoc]; exact add_le_add le_rfl (q.trans (h.scale10 (low10_only h))))

private theorem AtT.scale01 (h : AtT G P x y e t) :
    (1+w₀)*avg (N01 P x y e t).card ≤
      (1+τ₀)*LowCoef.V r₀ v₀*avg (Jset P x y e t).card := by
  have z := h.scale (low01 h)
  rw [avgN_mul,← mul_assoc,h.twocast] at z
  have wt : 0 ≤ w₀ := by
    rw [← h.wcast]
    exact mul_nonneg (h.ranges.taupos h.big).le (Nat.cast_nonneg _)
  have b : (1+w₀)*(1+2*τ₀) ≤ (1+τ₀)*LowCoef.V r₀ v₀ := by
    rw [h.ranges.w_eq h.big]
    have p := (h.ranges.taupos h.big).le
    linarith only [mul_le_mul_of_nonneg_right h.ranges.v_two p,sq_nonneg τ₀]
  have a := mul_le_mul_of_nonneg_left z (add_nonneg zero_le_one wt)
  rw [← mul_assoc] at a
  exact a.trans (mul_le_mul_of_nonneg_right b (avgN_nonneg _ _ _ _))

private theorem AtT.scaleJ (h : AtT G P x y e t) :
    avg (Jset P x y e t).card ≤ u₀*avg (Iset P x y e t).card +
      w₀*avg (N11 P x y e t).card + (v₀ / LowCoef.hh r₀ v₀)*avg (Cset P x y e t).card := by
  have z := h.scale (lowJ h)
  rw [avgN_add,avgN_add,avgN_mul,avgN_mul,avgN_mul,mul_add,mul_add,
    ← mul_assoc,← mul_assoc,← mul_assoc,h.ucast,h.wcast,h.tcast] at z
  exact z

theorem AtT.sum_bound (h : AtT G P x y e t) :
    avg ((N11 P x y e t).card + (N10 P x y e t).card + (N01 P x y e t).card +
      (N00 P x y e t).card) ≤
      LowCoef.V r₀ v₀ ^ 2*avg (N11 P x y e t).card +
      (1+τ₀)*(u₀*LowCoef.V r₀ v₀*avg (Iset P x y e t).card +
      (u₀*LowCoef.V r₀ v₀+LowCoef.eps r₀ v₀)*avg (Cset P x y e t).card) := by
  have a := h.scale10 (low10 h)
  rw [avgN_add,avgN_add] at a
  simp only [avgN_add]
  exact LowCoef.low_sum h.ranges h.big (avgN_nonneg _ _ _ _) (avgN_nonneg _ _ _ _)
    (avgN_nonneg _ _ _ _) a h.scale01 h.scaleJ

end
end V6.LCount
