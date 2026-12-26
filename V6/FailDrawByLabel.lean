import V6.FailDrawCost

/-! Summation over prescribed edge and terminal labels makes the
two output colors uniformly distributed up to omitted collisions. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}


private theorem unmask (_hk : 2 ≤ A.card) (f : Fin D → Fin D → ℝ) :
    avg A (fun i j => if i ≠ j then f i j else 0) = avg A f := by
  unfold avg
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ hj =>
    if_pos (Ne.symm (mem_erase.mp hj).1)

private theorem all_masked (hk : 2 ≤ A.card) (f : Fin D → Fin D → ℝ) :
    (∑ i ∈ A, ∑ j ∈ A, if i ≠ j then f i j else 0) =
      (A.card:ℝ)*(A.card-1)*avg A f := by
  have p : 2 ≤ (A.card:ℝ) := by exact_mod_cast hk
  unfold avg
  rw [mul_div_cancel₀ _ (mul_pos (by linarith) (by linarith)).ne']
  exact sum_congr rfl fun i _ => by
    rw [← filter_ne',sum_filter]
    exact sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h,Ne.symm]

private theorem byOne (hk : 2 ≤ A.card) (f : Fin D → Fin D → ℝ) (nn : ∀ i j, 0 ≤ f i j) :
    (∑ g ∈ A, avg A fun i _ => if g ≠ i then f g i else 0) ≤
      A.card*avg A f := by
  have hp : 2 ≤ (A.card:ℝ) := by exact_mod_cast hk
  have p := avg_nonneg (f:=f) hk fun i _ j _ => nn i j
  simp_rw [show ∀ g, avg A (fun i _ => if g ≠ i then f g i else 0) =
    (∑ i ∈ A, if g ≠ i then f g i else 0)/(A.card:ℝ) from fun _ => avg_first hk _]
  rw [← sum_div,all_masked hk f,mul_assoc,mul_div_cancel_left₀ _ (by linarith : (A.card:ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_right (by linarith) p

theorem label_table (hk : 2 ≤ A.card) (b : Bool → Fin D → Fin D → ℝ)
    (nn : ∀ s i j, 0 ≤ b s i j) (go : g ∉ A) :
    (∑ d, byLabel A b g d) ≤ A.card*avg A (b true) + Aᶜ.card*avg A (b false) := by
  rw [← sum_add_sum_compl A]
  refine add_le_add (le_trans (le_of_eq ?_) (byOne hk (b true) (nn true))) ?_
  · exact sum_congr rfl fun d hd => by simp only [byLabel,left,right,if_neg go,if_pos hd,
      decide_eq_true hd]
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun d hd => by
    have h := mem_compl.mp hd
    simp only [byLabel,left,right,if_neg go,if_neg h,decide_eq_false h]
    exact (unmask hk _).le

theorem label_row (hk : 2 ≤ A.card) (b : Bool → Fin D → Fin D → ℝ)
    (nn : ∀ s i j, 0 ≤ b s i j) :
    (∑ d, ∑ g, byLabel A b g d) ≤ D*(A.card*avg A (b true) + Aᶜ.card*avg A (b false)) := by
  let B := A.card*avg A (b true) + Aᶜ.card*avg A (b false)
  have total : (A.card:ℝ) + Aᶜ.card = D := by exact_mod_cast (show A.card + Aᶜ.card = D by simp)
  have out : (∑ g ∈ Aᶜ, ∑ d, byLabel A b g d) ≤ (Aᶜ.card:ℝ)*B := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hg => label_table hk b nn (mem_compl.mp hg)
  have ins : (∑ d ∈ A, ∑ g ∈ A, byLabel A b g d) ≤ A.card*(A.card*avg A (b true)) := by
    rw [sum_comm]
    have hp := avg_nonneg (f:=b true) hk fun _ _ _ _ => nn _ _ _
    calc
      _ = ∑ g ∈ A, ∑ d ∈ A, if g ≠ d then b true g d else 0 := by
        exact sum_congr rfl fun g hg => sum_congr rfl fun d hd => by
          simp only [byLabel,left,right,if_pos hg,if_pos hd,decide_eq_true hd]
          exact avg_const hk _
      _ = (A.card:ℝ)*(A.card-1)*avg A (b true) := all_masked hk _
      _ ≤ _ := by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.card) hp]
  have mixed : (∑ d ∈ Aᶜ, ∑ g ∈ A, byLabel A b g d) ≤ Aᶜ.card*(A.card*avg A (b false)) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun d hd => le_trans (le_of_eq ?_) (byOne hk (b false) (nn false))
    have h := mem_compl.mp hd
    exact sum_congr rfl fun g hg => by
      simp only [byLabel,left,right,if_pos hg,if_neg h,decide_eq_false h]
  rw [sum_comm,← sum_add_sum_compl A,sum_comm (s:=A),← sum_add_sum_compl A
    (fun d => ∑ g ∈ A, byLabel A b g d)]
  exact (add_le_add (add_le_add ins mixed) out).trans_eq (by unfold B; rw [← total]; ring)

end
end V6.FailDraw
