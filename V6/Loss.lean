import V6.LossModel
import V6.LossPairs

/-!
Lemma 2.2. Reindex the second sweep by its input coloring and reverse the
order of the labels. In the resulting sum only one of the two losses can
occur. When the labels are linked neither can occur.
-/
namespace V6.Loss
open Finset
noncomputable section
open scoped Classical

/-- R can distinguish arbitrary tests ending at the same terminal. -/
abbrev Tests (Ω D T R : Type*) := Ω → D → D → Finset (R × T)

variable {Ω D T R X : Type*}
  (s : Sweep Ω D T) (r : Tests Ω D T R) (H : Ω → ℝ)

/-- Tests whose first loss occurs at sweep one. -/
def firstLost (ω : Ω) (i j : D) : Finset (R × T) :=
  (r ω i j).filter fun z => s.mi ω i z.2 ∧ ¬ s.mo (s.sw i ω) z.2

/-- Tests whose first loss occurs at sweep two. -/
def secondLost (ω : Ω) (i j : D) : Finset (R × T) :=
  (r ω i j).filter fun z => s.mi ω i z.2 ∧ s.mo (s.sw i ω) z.2 ∧
    ¬ s.mi (s.sw j (s.sw i ω)) j z.2

/-- Counting losses only once is exact, even if both requests would fail. -/
theorem disjoint_losses (ω : Ω) (i j : D) :
    Disjoint (firstLost s r ω i j) (secondLost s r ω i j) := by
  refine disjoint_left.mpr ?_
  intro z hz hz'
  exact (mem_filter.mp hz).2.2 (mem_filter.mp hz').2.2.1

/-- The bound on the inverse images of a lost endpoint; ω is the coloring
immediately before the sweep at which the loss occurs. -/
def Capacity : Prop := ∀ ω i j, i ≠ j → ∀ t : T,
    (((firstLost s r ω i j).filter fun z => z.2 = t).card : ℝ) ≤ H ω ∧
    (((secondLost s r ((s.sw i).symm ω) i j).filter fun z => z.2 = t).card : ℝ) ≤ H ω

def losses (ω : Ω) (i j : D) : ℝ :=
  ((firstLost s r ω i j).card : ℝ) + ((secondLost s r ω i j).card : ℝ)

/-- Passing from a single endpoint to all inverse images in the test set. -/
private theorem unique_fiber (b : Finset (R × T)) (p : Option T) (k : ℝ)
    (hk : 0 ≤ k) (he : ∀ z ∈ b, p = some z.2)
    (hc : ∀ t, ((b.filter fun z => z.2 = t).card : ℝ) ≤ k) : (b.card : ℝ) ≤ k := by
  cases p with
  | none =>
    have hb : b = ∅ := eq_empty_of_forall_not_mem fun z hz => by
      have := he z hz
      contradiction
    simpa [hb] using hk
  | some t =>
    have hf : (b.filter fun z => z.2 = t) = b :=
      filter_true_of_mem fun z hz => (Option.some.inj (he z hz)).symm
    simpa only [hf] using hc t

theorem cost_one_order [Fintype T] [DecidableEq T]
    (hH : ∀ ω, 0 ≤ H ω) (cap : Capacity s r H) (ω : Ω) (i j : D) (hij : i ≠ j) :
    ((firstLost s r ω i j).card : ℝ) +
      ((secondLost s r ((s.sw j).symm ω) j i).card : ℝ) ≤
      H ω * (1 - linked (s.a ω) i j) := by
  have h₁ : ∀ z ∈ firstLost s r ω i j, s.endPt ω i = some z.2 ∧ s.a ω i = none := by
    intro z hz
    obtain ⟨-, hmi, hmo⟩ := mem_filter.mp hz
    exact s.first ω i z.2 hmi hmo
  have h₂ : ∀ z ∈ secondLost s r ((s.sw j).symm ω) j i,
      s.a ω i = some z.2 ∧ s.a ω j ≠ some z.2 := by
    intro z hz
    obtain ⟨-, hmi, hmo, hl⟩ := mem_filter.mp hz
    have ho := s.off _ _ _ hmi hmo
    rw [Equiv.apply_symm_apply] at hmo hl ho
    exact ⟨s.second _ _ _ hmo hl, ho⟩
  cases hai : s.a ω i with
  | none =>
    have hzero : secondLost s r ((s.sw j).symm ω) j i = ∅ := by
      refine eq_empty_of_forall_not_mem fun z hz => ?_
      have he := (h₂ z hz).1
      rw [hai] at he
      contradiction
    rw [linked_none _ hai, hzero]
    simp only [card_empty, Nat.cast_zero, add_zero, sub_zero, mul_one]
    exact unique_fiber _ (s.endPt ω i) _ (hH ω) (fun z hz => (h₁ z hz).1)
      (fun t => (cap ω i j hij t).1)
  | some t =>
    have hzero : firstLost s r ω i j = ∅ := by
      refine eq_empty_of_forall_not_mem fun z hz => ?_
      have he := (h₁ z hz).2
      rw [hai] at he
      contradiction
    rw [linked_some _ hai, hzero]
    simp only [card_empty, Nat.cast_zero, zero_add]
    by_cases haj : s.a ω j = some t
    · have hzero' : secondLost s r ((s.sw j).symm ω) j i = ∅ := by
        refine eq_empty_of_forall_not_mem fun z hz => ?_
        exact (h₂ z hz).2 (haj.trans (hai.symm.trans (h₂ z hz).1))
      simp [haj, hzero']
    · rw [if_neg haj, sub_zero, mul_one]
      exact unique_fiber _ (s.a ω i) _ (hH ω) (fun z hz => (h₂ z hz).1)
        (fun t => (cap ω j i hij.symm t).2)

def mean [Fintype Ω] (b : Ω → ℝ) : ℝ := (∑ ω, b ω) / Fintype.card Ω

variable [Fintype Ω] [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]

theorem total_cost (h : 2 ≤ Fintype.card D) (hH : ∀ ω, 0 ≤ H ω)
    (cap : Capacity s r H) :
    (∑ ω, pairMean (losses s r ω)) ≤ ∑ ω, H ω * (1 - pairMean (linked (s.a ω))) := by
  have he : ∀ i j, (∑ ω, ((secondLost s r ((s.sw j).symm ω) j i).card : ℝ)) =
      ∑ ω, ((secondLost s r ω j i).card : ℝ) :=
    fun i j => (s.sw j).symm.sum_comp (fun ω => ((secondLost s r ω j i).card : ℝ))
  have hc := pairMean_mono h (b := fun i j => ∑ ω, (((firstLost s r ω i j).card : ℝ) +
      ((secondLost s r ((s.sw j).symm ω) j i).card : ℝ)))
      (c := fun i j => ∑ ω, H ω * (1 - linked (s.a ω) i j))
      (fun i j hij => sum_le_sum fun ω _ => cost_one_order s r H hH cap ω i j hij)
  simp only [sum_add_distrib, he] at hc
  rw [pairMean_add, pairMean_comm (fun i j => ∑ ω, ((secondLost s r ω i j).card : ℝ)),
    pairMean_sum (fun ω i j => H ω * (1 - linked (s.a ω) i j))] at hc
  simp only [pairMean_smul, pairMean_sub, pairMean_unif h] at hc
  rw [← pairMean_sum (losses s r)]
  simp only [losses, sum_add_distrib, pairMean_add]
  exact hc

/-- V6, Lemma 2.2 for one outside color. -/
theorem two_sweeps (h : 2 ≤ Fintype.card D) (hH : ∀ ω, 0 ≤ H ω)
    (cap : Capacity s r H) :
    mean (fun ω => pairMean (losses s r ω)) ≤
      mean (fun ω => H ω * (1 - ∑ t, d D * freq (s.a ω) t *
        (d D * freq (s.a ω) t - 1) / norm D)) := by
  have ht := total_cost s r H h hH cap
  simp_rw [linked_expect h] at ht
  exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)

/-- V6, Lemma 2.2 summed over all outside colors X. The cardinality of X
is Δ - k. The argument uses the same H for every outside color. -/
theorem sum_two_sweeps [Fintype X] (S : X → Sweep Ω D T) (R₀ : X → Tests Ω D T R)
    (h : 2 ≤ Fintype.card D) (hH : ∀ ω, 0 ≤ H ω)
    (cap : ∀ ξ, Capacity (S ξ) (R₀ ξ) H) :
    (∑ ξ, mean (fun ω => pairMean (losses (S ξ) (R₀ ξ) ω))) ≤
      mean (fun ω => H ω * ((Fintype.card X : ℝ) - C (fun ξ => (S ξ).a ω))) := by
  unfold mean
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum (fun ξ _ => total_cost (S ξ) (R₀ ξ) H h hH (cap ξ))) ?_
  rw [sum_comm]
  refine sum_le_sum fun ω _ => le_of_eq ?_
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, C_sum]

end
end V6.Loss
