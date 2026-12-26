import V6.Escape

namespace V6.Escape
open Finset
open scoped Classical
noncomputable section
variable {T A : Type*} {U : Finset T} {M : Finset A} {n b : ℕ}


def bill (U : Finset T) (M : Finset A) (B : T → Finset A) : ℝ :=
  ∑ t ∈ U, ((M ∩ B t).card : ℝ) / M.card

def F1 (n : ℕ) : ℝ := 12 * T1 n / ((n:ℝ) - 1) + 2 / ((n:ℝ) - 3)
def F2 (n : ℕ) : ℝ := 6 * T2 n / (n:ℝ) + 6 * T1 n / ((n:ℝ) - 1)

theorem bill_le (B : T → Finset A) (hb : ∀ t ∈ U, (B t).card ≤ 6)
    (hc : U.card ≤ b) (hm : n ≤ M.card) (hn : 0 < n) :
    bill U M B ≤ 6 * b / (n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ∑ _t ∈ U, (6:ℝ) / n := by
      apply sum_le_sum
      intro t ht
      refine div_le_div₀ (by norm_num) ?_ hn' (by exact_mod_cast hm)
      exact_mod_cast (card_le_card (show M ∩ B t ⊆ B t from inter_subset_right)).trans (hb t ht)
    _ = 6 * U.card / (n:ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr

theorem last_cost (B : T → Finset A) (hb : ∀ t ∈ U, (B t).card ≤ 6)
    (hM : n-1 ≤ M.card) (hn : 11 ≤ n)
    (hloss : ∀ i ∈ M, (legal U B i).card ≤ 1) :
    bill U M B ≤ 6 * T1 n / ((n:ℝ)-1) := by
  have hh := bill_le B hb (last_choice B hb hM hn hloss) hM (by omega)
  rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hh

theorem outside_cost (B : T → Finset A) (L : A → Finset T)
    (hb : ∀ t ∈ U, (B t).card ≤ 6)
    (hM : n ≤ M.card) (hn : 11 ≤ n)
    (hearly : ∀ i ∈ M, (L i).card ≤ 2)
    (hfinal : ∀ i ∈ M, ∀ j ∈ M.erase i, (legal (legal U B i \ L i) B j).card ≤ 1) :
    bill U M B + (∑ i ∈ M, bill (legal U B i \ L i) (M.erase i) B) / M.card ≤ F2 n := by
  obtain ⟨hc, _⟩ := both_choices B L hb hM hn hearly hfinal
  refine add_le_add (bill_le B hb hc hM (by omega)) ?_
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < M.card by omega) : (0:ℝ) < M.card)).mpr
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => last_cost B
    (fun t ht => hb t (mem_filter.mp (mem_sdiff.mp ht).1).1) ?_ hn (hfinal i hi)
  rw [card_erase_of_mem hi]
  omega

theorem mixed_cost {p q X Y : ℝ} (hn : 11 ≤ n)
    (hp : p ≤ 6 * T1 n / ((n:ℝ)-1)) (hq : q ≤ 6 * T1 n / ((n:ℝ)-1))
    (hX : X ≤ 1) (hY : Y ≤ ((n:ℝ)-1)/((n:ℝ)-3) * X) :
    p + q + (Y-X) ≤ F1 n := by
  have hr : (11:ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : 0 < (n:ℝ)-3 := by linarith
  have h : ((n:ℝ)-1)/((n:ℝ)-3) * X - X = 2 / ((n:ℝ)-3) * X := by
    field_simp
    ring
  have z := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 2 / ((n:ℝ)-3))
  unfold F1
  rw [show 12 * (T1 n:ℝ) / ((n:ℝ)-1) = 6 * T1 n / ((n:ℝ)-1) + 6 * T1 n / ((n:ℝ)-1) by ring]
  exact add_le_add (add_le_add hp hq) (by rw [mul_one, ← h] at z; exact (sub_le_sub hY (le_refl X)).trans z)

end
end V6.Escape
