import V6.LateScore
import V6.RetainPostFull
namespace V6.DCount.Late
open Color Finset Dispatch
open scoped Classical
noncomputable section
variable {D : ℕ} {A O : Finset (Fin D)} {c : Fin D}

def charge (c : Fin D) (b : Fin D → Fin D → ℝ) : Charge D :=
  fun g d i j => if c = g ∨ c = d then 0 else b i j

def total (A : Finset (Fin D)) (b : Fin D → Fin D → ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.erase i, b i j

theorem erase_sum (O : Finset (Fin D)) (b : Fin D → ℝ) (h : b c = 0) :
    ∑ i ∈ O, b i = ∑ i ∈ O.erase c, b i := by
  by_cases hc : c ∈ O
  · rw [← add_sum_erase _ b hc,h,zero_add]
  · rw [erase_eq_of_not_mem hc]

theorem charge_in (hc : c ∉ A) (b : Fin D → Fin D → ℝ) :
    (∑ i ∈ A, ∑ j ∈ A.erase i, charge c b i j i j) = total A b := by
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  exact if_neg (fun h => hc (h.elim (fun e => e.symm ▸ hi)
    (fun e => e.symm ▸ (mem_erase.mp hj).2)))

theorem charge_mix (hc : c ∉ A) (O : Finset (Fin D)) (b : Fin D → Fin D → ℝ) :
    (∑ g ∈ O, ∑ i ∈ A, ((∑ j ∈ A.erase i, charge c b i g i j) / ((A.card:ℝ)-1) +
       (∑ j ∈ A.erase i, charge c b g i i j) / ((A.card:ℝ)-1))) =
    ((O.erase c).card:ℝ)*(total A b / ((A.card:ℝ)-1) + total A b / ((A.card:ℝ)-1)) := by
  rw [erase_sum (c := c) O _ (by simp [charge]),← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro g hg
  unfold total
  rw [sum_add_distrib,← sum_div,← sum_div]
  have h (i) (hi : i ∈ A) : c ≠ i := by rintro rfl; exact hc hi
  have e := Ne.symm (mem_erase.mp hg).1
  congr 2 <;> apply sum_congr rfl <;> intro i hi <;> simp [charge,h i hi,e]

theorem charge_out (A O : Finset (Fin D)) (c : Fin D) (b : Fin D → Fin D → ℝ) :
    (∑ g ∈ O, ∑ d ∈ O.erase g, total A (charge c b g d) / ((A.card:ℝ)*(A.card-1))) =
    ((O.erase c).card:ℝ)*(((O.erase c).card:ℝ)-1)*
      (total A b / ((A.card:ℝ)*(A.card-1))) := by
  rw [erase_sum (c := c) O _ (by simp [charge,total]),mul_assoc]
  conv_rhs => rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro g hg
  have e := Ne.symm (mem_erase.mp hg).1
  rw [erase_sum (c := c) (O.erase g) _ (by simp [charge,total]), erase_right_comm]
  have cc : (((O.erase c).erase g).card:ℝ) = ((O.erase c).card:ℝ)-1 := by
    rw [card_erase_of_mem hg,Nat.cast_sub (card_pos.mpr ⟨g,hg⟩),Nat.cast_one]
  conv_rhs => rw [← cc,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro d hd
  have f := Ne.symm (mem_erase.mp (mem_erase.mp hd).2).1
  have hh : charge c b g d = b := by funext i j; simp [charge,e,f]
  rw [hh]

end
end V6.DCount.Late
