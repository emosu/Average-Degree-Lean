import V6.FailPairPrefix

/-! An additive capacity allowance depending on the single inside
draw i. We apply the one-order loss theorem after reversing sweep two. -/
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {Ω J V L : Type} [Fintype Ω] [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V]
  (s : Sweep Ω J V) (T : Tests Ω J V L) (H : Ω → ℝ) (E : Ω → J → ℝ)

theorem first_mean (hm : 2 ≤ Fintype.card J) (f : J → ℝ) :
    pairMean (fun i _ : J => f i) = (∑ i, f i)/d J := by
  have pos := one_lt_d hm
  have dp : 0 < d J := by linarith
  have sub : 0 < d J-1 := by linarith
  rw [pairMean,pairSum_eq,Loss.norm]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  change (d J * (∑ i, f i) - ∑ i, f i)/(d J*(d J-1)) = _
  field_simp
  ring

def spent₁ (Q : Ω) (i j : J) :=
  (H Q + E Q i)*((firstLost s T Q i j).card:ℝ)

def spent₂ (Q : Ω) (i j : J) :=
  (H (s.sw i Q) + E (s.sw i Q) i)*((secondLost s T Q i j).card:ℝ)

omit [Fintype Ω] [Fintype J] [DecidableEq J] in
theorem cost_order (hp : ∀ Q, 0 ≤ H Q) (ep : ∀ Q i, 0 ≤ E Q i)
    (cap : Capacity s T (fun _ => 1)) (Q : Ω) (i j : J) (ne : i ≠ j) :
    spent₁ s T H E Q i j + spent₂ s T H E ((s.sw j).symm Q) j i ≤
      H Q*(1-linked (s.a Q) i j) + E Q i + E Q j := by
  have c := cost_one_order s T (fun _ => 1) (fun _ => zero_le_one) cap Q i j ne
  rw [one_mul] at c
  have a : ((firstLost s T Q i j).card:ℝ) ≤ 1 := by
    linarith only [c,linked_nonneg (s.a Q) i j,
      Nat.cast_nonneg (α:=ℝ) (secondLost s T ((s.sw j).symm Q) j i).card]
  have b : ((secondLost s T ((s.sw j).symm Q) j i).card:ℝ) ≤ 1 := by
    linarith only [c,linked_nonneg (s.a Q) i j,Nat.cast_nonneg (α:=ℝ) (firstLost s T Q i j).card]
  unfold spent₁ spent₂
  rw [Equiv.apply_symm_apply]
  linarith only [mul_le_mul_of_nonneg_left c (hp Q),mul_le_mul_of_nonneg_left a (ep Q i),
    mul_le_mul_of_nonneg_left b (ep Q j)]

theorem cost_total (hm : 2 ≤ Fintype.card J) (hp : ∀ Q, 0 ≤ H Q)
    (ep : ∀ Q i, 0 ≤ E Q i) (cap : Capacity s T (fun _ => 1)) :
    (∑ Q, pairMean fun i j => spent₁ s T H E Q i j + spent₂ s T H E Q i j) ≤
      ∑ Q, (H Q*(1-pairMean (linked (s.a Q))) + 2*(∑ i, E Q i)/d J) := by
  have re (i j : J) : (∑ Q, spent₂ s T H E ((s.sw j).symm Q) j i) =
      ∑ Q, spent₂ s T H E Q j i :=
    (s.sw j).symm.sum_comp (fun Q => spent₂ s T H E Q j i)
  have bound := pairMean_mono hm
    (b:=fun i j => ∑ Q, (spent₁ s T H E Q i j + spent₂ s T H E ((s.sw j).symm Q) j i))
    (c:=fun i j => ∑ Q, (H Q*(1-linked (s.a Q) i j)+E Q i+E Q j))
    (fun i j ne => sum_le_sum fun Q _ => cost_order s T H E hp ep cap Q i j ne)
  rw [pairMean_sum (fun Q i j => H Q*(1-linked (s.a Q) i j)+E Q i+E Q j)] at bound
  simp only [sum_add_distrib,re,pairMean_add] at bound
  rw [pairMean_comm (fun i j => ∑ Q, spent₂ s T H E Q i j),
    pairMean_sum (spent₁ s T H E),pairMean_sum (spent₂ s T H E)] at bound
  have dual (Q : Ω) : pairMean (fun _ j : J => E Q j) = (∑ i, E Q i)/d J :=
    (pairMean_comm (fun i _ : J => E Q i)).trans (first_mean hm _)
  simp only [pairMean_add,pairMean_smul,pairMean_sub,pairMean_unif hm,first_mean hm,dual,
    sum_add_distrib] at bound ⊢
  simp_rw [show ∀ v : ℝ, 2*v/d J = v/d J + v/d J by intro v; ring,sum_add_distrib]
  linarith only [bound]

end
end V6.FailWalk
