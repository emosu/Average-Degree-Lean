import V6.FDirectHit
import V6.FDirectTableMean

/-! Cost of conditioning the two sweeps in the table on a sublist.
A single free choice also costs at most the two-choice factor. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x y z t : V}
    {a e g d i j c : Fin D} {A O F : Finset (Fin D)}

private theorem ratio_one {k m : ℕ} {s t : ℝ} (hn : 11 ≤ n) (nm : n ≤ m) (mk : m ≤ k)
    (p : 0 ≤ t) (st : s ≤ t) :
    s / ((m:ℝ)-1) ≤ Saving.omega k n * (t / ((k:ℝ)-1)) := by
  have hp : (11:ℝ) ≤ n := by exact_mod_cast hn
  have hm : (n:ℝ) ≤ m := by exact_mod_cast nm
  have hk : (m:ℝ) ≤ k := by exact_mod_cast mk
  have np : 0 < (n:ℝ)-1 := by linarith
  have kp : 0 < (k:ℝ)-1 := by linarith
  have pn : 0 < (n:ℝ) := by linarith
  refine (div_le_div₀ p st np (by linarith : (n:ℝ)-1 ≤ (m:ℝ)-1)).trans ?_
  have eq : Saving.omega k n * (t / ((k:ℝ)-1)) = ((k:ℝ)/n) * (t / ((n:ℝ)-1)) := by
    unfold Saving.omega
    field_simp
    ring
  rw [eq]
  exact le_mul_of_one_le_left (div_nonneg p np.le) ((one_le_div pn).mpr (hm.trans hk))

private theorem ratio_two {k m : ℕ} {s t : ℝ} (hn : 11 ≤ n) (nm : n ≤ m) (mk : m ≤ k)
    (p : 0 ≤ t) (st : s ≤ t) :
    s / ((m:ℝ)*(m-1)) ≤ Saving.omega k n * (t / ((k:ℝ)*(k-1))) := by
  have hp : (11:ℝ) ≤ n := by exact_mod_cast hn
  have hm : (n:ℝ) ≤ m := by exact_mod_cast nm
  have hk : (m:ℝ) ≤ k := by exact_mod_cast mk
  have np : 0 < (n:ℝ)-1 := by linarith
  have kp : 0 < (k:ℝ)-1 := by linarith
  have pn : 0 < (n:ℝ) := by linarith
  have pk : 0 < (k:ℝ) := by linarith
  refine (div_le_div₀ p st (mul_pos pn np)
    (mul_le_mul hm (sub_le_sub hm le_rfl) np.le (pn.le.trans hm))).trans ?_
  unfold Saving.omega
  exact le_of_eq (by field_simp; ring)

def single (P : Color V D) (x : V) (g i : Fin D) : ℝ :=
  (∑ j ∈ (P.missing x).erase i, ((Late.lost P x g i j).card:ℝ)) / (((P.missing x).card:ℝ)-1)

def double (P : Color V D) (x : V) (g d : Fin D) : ℝ :=
  (∑ i ∈ P.missing x, ∑ j ∈ (P.missing x).erase i,
    ((Late.lost (P.sweep x i d) x g i j).card:ℝ)) /
    (((P.missing x).card:ℝ)*((P.missing x).card-1))

theorem single_ratio (sub : A ⊆ P.missing x) (hA : n ≤ A.card) (hn : 11 ≤ n)
    (hg : g ∉ P.missing x) (hi : i ∈ A) :
    (∑ j ∈ A.erase i, ((Direct.bad P x g i i {i,j}).card:ℝ)) / ((A.card:ℝ)-1)
      ≤ Saving.omega (P.missing x).card n * single P x g i := by
  apply ratio_one hn hA (card_le_card sub) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i sub)
    (fun _ _ _ => Nat.cast_nonneg (α:=ℝ) _))
  exact sum_le_sum fun _ hj => Nat.cast_le.mpr (card_le_card
    (late_mixed (sub hi) (sub (mem_erase.mp hj).2) hg (mem_erase.mp hj).1))

theorem double_ratio (sub : A ⊆ P.missing x) (hA : n ≤ A.card) (hn : 11 ≤ n)
    (g d : Fin D) :
    (∑ i ∈ A, ∑ j ∈ A.erase i, ((Late.lost (P.sweep x i d) x g i j).card:ℝ)) /
      ((A.card:ℝ)*(A.card-1)) ≤ Saving.omega (P.missing x).card n * double P x g d := by
  apply ratio_two hn hA (card_le_card sub) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Nat.cast_nonneg _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg (α:=ℝ) _))
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset_erase i sub)
    (fun _ _ _ => Nat.cast_nonneg (α:=ℝ) _)

end
end V6.DCount.Dispatch
