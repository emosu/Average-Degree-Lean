import V6.AsBlankBase
import V6.AsAuxTerminal

/-! Sum the active blank inequality before multiplying by the load.
The correction on the chosen neighbors is controlled by the first
deficiency estimate, and inactive blanks are contained in dirty. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x : V}
  {ε δ t q : ℝ}

variable {c : ∀ x, Choice G D x ε} {h τ : V → V → V → ℝ}

theorem inactive_cost (G : Graph V) (D M : ℕ) (ep : 0 ≤ ε) (x : V) :
    (∑ y ∈ G.N x, inactive G D M x y)/D ≤ slack G D M ε x := by
  unfold inactive slack
  by_cases h : G.p D x ≤ M
  · rw [if_pos h,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
    intro y hy
    obtain ⟨a,_,b⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨a,fun u => b u.2⟩
  simp only [h,false_and,if_false,sum_const_zero,zero_div,add_zero]
  positivity

theorem flag_sum (c : Choice G D x ε) (r : ℝ) (f : V → ℝ) :
    (∑ y ∈ G.N x, r*flag c y*f y) = ∑ y ∈ c.X, r*f y := by
  simp only [flag,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr c.sub]

theorem rows_price (crit : G.Critical D) (ep : 0 ≤ ε) (eu : ε ≤ 1)
    (c : ∀ x, Choice G D x ε)
    (rows : ∀ y ∈ G.N x, RowBound G D M x y (c x) (h x y) (τ x y)) :
    ((G.deg x:ℝ)/D)*phi G D M x (c x).q + 2*j G D M x*(c x).q^2 ≤
      (∑ y ∈ G.N x, T G D (fun t => h x y t * gainRow G D M x t) y)/D +
      (∑ y ∈ (c x).X, j G D M x * T G D (fun t => τ x y t*Weights.W (G.p D t)) y)/D +
      (∑ y ∈ (c x).X, j G D M x * T G D (fun t => Weights.ψ (G.p D t)) y)/D +
      (12*ε + 18*slack G D M ε x + 4/D) := by
  have d : 0 < (D:ℝ) := Nat.cast_pos.mpr ((crit.deg_pos x).trans_le (crit.cap x))
  have r := div_le_div_of_nonneg_right
    (sum_le_sum (s:=G.N x) fun y hy => (rows y hy).bound) d.le
  simp only [sum_add_distrib] at r
  rw [flag_sum (c x) (2*j G D M x) (fun _ => (c x).q),
    flag_sum (c x) (j G D M x) (fun y => T G D (fun t => τ x y t*Weights.W (G.p D t)) y),
    flag_sum (c x) (j G D M x) (fun y => T G D (fun t => Weights.ψ (G.p D t)) y),
    flag_sum (c x) 2 (fun y => (G.p D y:ℝ)/D)] at r
  simp only [sum_const,nsmul_eq_mul,← show G.deg x = (G.N x).card from rfl,
    ← mul_sum,← sum_div] at r
  have first : (∑ y ∈ (c x).X, (G.p D y:ℝ))/D ≤ 2 :=
    (Aux.first_cost crit ep (c x)).trans (by linarith)
  have inactive := inactive_cost G D M ep x
  have base := mul_le_of_le_one_left
    (show 0 ≤ 12*ε+8*slack G D M ε x from add_nonneg (by positivity)
      (mul_nonneg (by norm_num) (slack_nn G D M ep x)))
    ((div_le_one d).mpr (Nat.cast_le.mpr (crit.cap x)))
  have firstD := div_le_div_of_nonneg_right first d.le
  simp only [T,← mul_sum,← sum_div] at r ⊢
  simp only [Choice.q,spot,div_eq_mul_inv] at r inactive base firstD ⊢
  linarith only [r,firstD,base,inactive]

end
end V6.Asym