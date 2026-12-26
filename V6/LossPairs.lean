import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

/-!
Double counting ordered pairs of distinct labels. All sums in this file are
finite and use the real numbers. The counting argument applies to an
arbitrary endpoint assignment, including repeated endpoints and stars.
-/
namespace V6.Loss
open Finset
noncomputable section

variable {D T X : Type*} [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]
  [Fintype X]

/-- Number of inside colors as a real scalar. -/
def d (D : Type*) [Fintype D] : ℝ := Fintype.card D

def norm (D : Type*) [Fintype D] : ℝ := d D * (d D - 1)

omit [DecidableEq D] in
theorem one_lt_d (h : 2 ≤ Fintype.card D) : 1 < d D := by
  unfold d
  exact_mod_cast (show 1 < Fintype.card D from h)

omit [DecidableEq D] in
theorem norm_pos (h : 2 ≤ Fintype.card D) : 0 < norm D :=
  mul_pos (lt_trans zero_lt_one (one_lt_d h)) (sub_pos.mpr (one_lt_d h))

/-- Averages over all orders of unequal pairs, with the diagonal removed. -/
def pairSum (b : D → D → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else b i j

def pairMean (b : D → D → ℝ) : ℝ := pairSum b / norm D

theorem pairSum_eq (b : D → D → ℝ) :
    pairSum b = (∑ i, ∑ j, b i j) - ∑ i, b i i := by
  unfold pairSum
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rhs; rw [← Fintype.sum_ite_eq i (b i)]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h]

theorem pairMean_unif (h : 2 ≤ Fintype.card D) (b : ℝ) :
    pairMean (fun _ _ : D => b) = b := by
  unfold pairMean
  rw [div_eq_iff (norm_pos h).ne', pairSum_eq]
  simp only [sum_const, card_univ, nsmul_eq_mul, norm, d]
  ring

theorem pairMean_comm (b : D → D → ℝ) :
    pairMean (fun i j => b j i) = pairMean b := by
  simp only [pairMean, pairSum_eq]
  rw [sum_comm]

theorem pairMean_sum (b : X → D → D → ℝ) :
    pairMean (fun i j => ∑ x, b x i j) = ∑ x, pairMean (b x) := by
  simp only [pairMean, pairSum_eq, ← sum_div, ← sum_sub_distrib]
  congr 1
  rw [sum_sub_distrib]
  have aux (i : D) : (∑ j, ∑ x, b x i j) = ∑ x, ∑ j, b x i j := sum_comm
  simp_rw [aux]
  rw [sum_comm, sum_comm (f := fun i x => b x i i)]
  simp only [sum_sub_distrib]

theorem pairMean_add (b c : D → D → ℝ) :
    pairMean (fun i j => b i j + c i j) = pairMean b + pairMean c := by
  simp only [pairMean, pairSum_eq, sum_add_distrib]
  ring

theorem pairMean_sub (b c : D → D → ℝ) :
    pairMean (fun i j => b i j - c i j) = pairMean b - pairMean c := by
  simp only [pairMean, pairSum_eq, sum_sub_distrib]
  ring

theorem pairMean_smul (k : ℝ) (b : D → D → ℝ) :
    pairMean (fun i j => k * b i j) = k * pairMean b := by
  simp only [pairMean, pairSum_eq, ← mul_sum]
  ring

theorem pairMean_mono (h : 2 ≤ Fintype.card D) {b c : D → D → ℝ}
    (le : ∀ i j, i ≠ j → b i j ≤ c i j) : pairMean b ≤ pairMean c := by
  apply div_le_div_of_nonneg_right _ (norm_pos h).le
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, le i j hij]

def hit (a : D → Option T) (i : D) (t : T) : ℝ := if a i = some t then 1 else 0

def freq (a : D → Option T) (t : T) : ℝ := (∑ i, hit a i t) / d D

omit [DecidableEq D] [Fintype T] in
theorem freq_eq_card (a : D → Option T) (t : T) :
    freq a t = ((univ.filter fun i => a i = some t).card : ℝ) / d D := by
  simp only [freq, hit, sum_boole]

/-- Indicator that two labels have a common non-star endpoint. -/
def linked (a : D → Option T) (i j : D) : ℝ := ∑ t, hit a i t * hit a j t

omit [Fintype D] [DecidableEq D] in
theorem linked_none (a : D → Option T) {i j : D} (h : a i = none) :
    linked a i j = 0 := by
  simp [linked, hit, h]

omit [Fintype D] [DecidableEq D] in
theorem linked_some (a : D → Option T) {i j : D} {t : T} (h : a i = some t) :
    linked a i j = if a j = some t then 1 else 0 := by
  unfold linked
  rw [sum_eq_single t]
  · simp [hit, h]
  · intro u _ hu
    simp [hit, h, Ne.symm hu]
  · simp

omit [Fintype D] [DecidableEq D] in
theorem linked_symm (a : D → Option T) (i j : D) :
    linked a i j = linked a j i := by
  simp only [linked, mul_comm]

omit [Fintype T] in
theorem count_one_vertex (h : 2 ≤ Fintype.card D) (a : D → Option T) (t : T) :
    pairMean (fun i j => hit a i t * hit a j t) =
      d D * freq a t * (d D * freq a t - 1) / norm D := by
  have hd : d D ≠ 0 := (lt_trans zero_lt_one (one_lt_d h)).ne'
  have hdiag (i : D) : hit a i t * hit a i t = hit a i t := by
    unfold hit
    split <;> simp
  rw [pairMean, pairSum_eq, ← sum_mul_sum, freq, mul_div_cancel₀ _ hd]
  simp only [hdiag, mul_sub, mul_one]

theorem linked_expect (h : 2 ≤ Fintype.card D) (a : D → Option T) :
    pairMean (linked a) = ∑ t, d D * freq a t * (d D * freq a t - 1) / norm D := by
  unfold linked
  rw [pairMean_sum (fun t i j => hit a i t * hit a j t)]
  exact sum_congr rfl fun t _ => count_one_vertex h a t

/-- The manuscript's C_D, for a fixed coloring. -/
def C (a : X → D → Option T) : ℝ :=
  pairMean (fun i j => ∑ ξ, linked (a ξ) i j)

theorem C_sum (a : X → D → Option T) :
    C a = ∑ ξ, pairMean (linked (a ξ)) :=
  pairMean_sum fun ξ => linked (a ξ)

/-- The pair-count identity preceding Lemma 2.2. -/
theorem pair_identity (h : 2 ≤ Fintype.card D) (a : X → D → Option T) :
    (∑ ξ, ∑ t, (freq (a ξ) t ^ 2 - freq (a ξ) t / d D)) = (1 - 1 / d D) * C a := by
  rw [C_sum, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [linked_expect h, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have hd : d D ≠ 0 := (lt_trans zero_lt_one (one_lt_d h)).ne'
  have hd' : d D - 1 ≠ 0 := (sub_pos.mpr (one_lt_d h)).ne'
  unfold norm
  field_simp
  ring

end
end V6.Loss
