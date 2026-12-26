import V6.DMixFee
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 5. The allowance for at most six forbidden choices per test. -/
namespace V6.Escape
open Finset
open scoped Classical
noncomputable section
variable {T A : Type*} {U : Finset T} {M : Finset A} {n b : ℕ}

def T1 (n : ℕ) := (n - 1) / (n - 7)
def T2 (n : ℕ) := ((2 + T1 n) * n) / (n - 6)

def legal (U : Finset T) (B : T → Finset A) (i : A) := U.filter fun t => i ∉ B t

theorem capacity (B : T → Finset A)
    (hb : ∀ t ∈ U, (B t).card ≤ 6)
    (hM : n ≤ M.card) (hn : 7 ≤ n)
    (hcap : ∀ i ∈ M, (legal U B i).card ≤ b) :
    U.card ≤ (b * n) / (n - 6) := by
  have hsum : U.card * (M.card - 6) ≤ M.card * b := by
    calc
      _ = ∑ _t ∈ U, (M.card - 6) := by simp
      _ ≤ ∑ t ∈ U, ∑ i ∈ M, if i ∉ B t then 1 else (0 : ℕ) := by
        refine sum_le_sum fun t ht => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        have h : M ⊆ (M.filter fun i => i ∉ B t) ∪ B t := by
          intro i hi
          by_cases g : i ∈ B t
          · exact mem_union_right _ g
          · exact mem_union_left _ (mem_filter.mpr ⟨hi,g⟩)
        have g := (card_le_card h).trans (card_union_le _ _)
        have := hb t ht
        omega
      _ = ∑ i ∈ M, (legal U B i).card := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; rfl
      _ ≤ ∑ _i ∈ M, b := sum_le_sum hcap
      _ = _ := by simp
  apply (Nat.le_div_iff_mul_le (by omega : 0 < n-6)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < M.card)
  have he : M.card * (n-6) ≤ (M.card-6) * n := by
    rw [Nat.mul_sub, Nat.sub_mul, mul_comm 6]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right 6 hM) _
  calc
    _ = U.card * (M.card * (n-6)) := by ring
    _ ≤ U.card * ((M.card-6) * n) := Nat.mul_le_mul_left _ he
    _ = U.card * (M.card-6) * n := by ring
    _ ≤ M.card * b * n := Nat.mul_le_mul_right _ hsum
    _ = _ := by ring

theorem last_choice (B : T → Finset A) (hb : ∀ t ∈ U, (B t).card ≤ 6)
    (hM : n-1 ≤ M.card) (hn : 11 ≤ n)
    (hloss : ∀ i ∈ M, (legal U B i).card ≤ 1) : U.card ≤ T1 n := by
  simpa [T1, Nat.sub_sub] using capacity B hb hM (by omega) hloss

theorem both_choices (B : T → Finset A) (L : A → Finset T)
    (hb : ∀ t ∈ U, (B t).card ≤ 6)
    (hM : n ≤ M.card) (hn : 11 ≤ n)
    (hearly : ∀ i ∈ M, (L i).card ≤ 2)
    (hfinal : ∀ i ∈ M, ∀ j ∈ M.erase i, (legal (legal U B i \ L i) B j).card ≤ 1) :
    U.card ≤ T2 n ∧ ∀ i ∈ M, (legal U B i \ L i).card ≤ T1 n := by
  have h : ∀ i ∈ M, (legal U B i \ L i).card ≤ T1 n := by
    intro i hi
    refine last_choice B (fun t ht => hb t (mem_filter.mp (mem_sdiff.mp ht).1).1)
      ?_ hn (hfinal i hi)
    rw [card_erase_of_mem hi]
    omega
  refine ⟨capacity B hb hM (by omega) ?_, h⟩
  intro i hi
  have he : legal U B i ⊆ L i ∪ (legal U B i \ L i) := by
    intro t ht
    by_cases ha : t ∈ L i
    · exact mem_union_left _ ha
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ht, ha⟩)
  exact ((card_le_card he).trans (card_union_le _ _)).trans (Nat.add_le_add (hearly i hi) (h i hi))

end
end V6.Escape
