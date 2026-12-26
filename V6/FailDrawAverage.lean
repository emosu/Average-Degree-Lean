import V6.FailDrawBase

/-! Uniform ordered draws. Prescribed entries are substituted only
after this average, preserving the uniform first entry for every
outside missing label. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}


def avg (A : Finset (Fin D)) (f : Fin D → Fin D → ℝ) :=
  (∑ i ∈ A, ∑ j ∈ A.erase i, f i j) / ((A.card:ℝ)*(A.card-1))

variable {f q : Fin D → Fin D → ℝ}

theorem avg_mono (hk : 2 ≤ A.card)
    (ineq : ∀ i ∈ A, ∀ j ∈ A.erase i, f i j ≤ q i j) : avg A f ≤ avg A q := by
  have hp : 2 ≤ (A.card:ℝ) := by exact_mod_cast hk
  exact div_le_div_of_nonneg_right (sum_le_sum fun i hi => sum_le_sum (ineq i hi))
    (mul_nonneg (Nat.cast_nonneg _) (by linarith))

theorem avg_nonneg (hk : 2 ≤ A.card)
    (nn : ∀ i ∈ A, ∀ j ∈ A.erase i, 0 ≤ f i j) : 0 ≤ avg A f := by
  have h := avg_mono (f:=fun _ _ => 0) hk nn
  simpa only [avg,sum_const_zero,zero_div] using h

theorem avg_add (A : Finset (Fin D)) (f q : Fin D → Fin D → ℝ) :
    avg A (fun i j => f i j + q i j) = avg A f + avg A q := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_smul (A : Finset (Fin D)) (a : ℝ) (f : Fin D → Fin D → ℝ) :
    avg A (fun i j => a*f i j) = a*avg A f := by
  simp only [avg,← mul_sum,mul_div_assoc]

theorem avg_sum {α : Type*} (A : Finset (Fin D)) (X : Finset α) (f : α → Fin D → Fin D → ℝ) :
    (∑ t ∈ X, avg A (f t)) = avg A (fun i j => ∑ t ∈ X, f t i j) := by
  unfold avg
  rw [← sum_div,sum_comm]
  exact congrArg (· / _) (sum_congr rfl fun _ _ => sum_comm)

theorem avg_swap (A : Finset (Fin D)) (f : Fin D → Fin D → ℝ) :
    avg A (fun i j => f j i) = avg A f := by
  unfold avg
  congr 1
  simp only [← filter_ne',sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h,Ne.symm]

theorem avg_first (hk : 2 ≤ A.card) (f : Fin D → ℝ) :
    avg A (fun i _ => f i) = (∑ i ∈ A, f i) / (A.card:ℝ) := by
  have hp : 2 ≤ (A.card:ℝ) := by exact_mod_cast hk
  have sz (i) (hi : i ∈ A) : ((A.erase i).card:ℝ) = (A.card:ℝ)-1 := by
    rw [card_erase_of_mem hi,Nat.cast_sub (by omega),Nat.cast_one]
  unfold avg
  have eq : (∑ i ∈ A, ∑ _j ∈ A.erase i, f i) = ((A.card:ℝ)-1)*∑ i ∈ A,f i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [sum_const,nsmul_eq_mul,sz i hi]
  rw [eq,mul_comm (A.card:ℝ) _,mul_div_mul_left _ _ (by linarith : (A.card:ℝ)-1 ≠ 0)]

theorem avg_const (hk : 2 ≤ A.card) (c : ℝ) : avg A (fun _ _ => c) = c := by
  rw [avg_first hk (fun _ => c),sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (by
    exact_mod_cast (show A.card ≠ 0 by omega) : (A.card:ℝ) ≠ 0)]

def bar (T : Finset (Fin D)) (i : Fin D) : ℝ := if i ∈ T then 1 else 0

theorem avg_bar (hk : 2 ≤ A.card) (T : Finset (Fin D)) :
    avg A (fun i j => bar T i + bar T j) ≤ 2*T.card/(A.card:ℝ) := by
  have h := avg_swap A (fun i _ => bar T i)
  rw [avg_add A (fun i _ => bar T i) (fun _ j => bar T j),h,avg_first hk]
  simp only [bar,sum_boole,filter_mem_eq_inter,← add_div]
  rw [two_mul]
  exact div_le_div_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr (card_le_card inter_subset_right))
      (Nat.cast_le.mpr (card_le_card inter_subset_right))) (Nat.cast_nonneg _)

end
end V6.FailDraw
