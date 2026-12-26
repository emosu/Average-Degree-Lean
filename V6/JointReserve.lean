import V6.JointCostBase
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! Passing from a uniform event at each fixed three-color reserve to
the product of the uniform laws on colorings and reserves. -/
namespace V6.Joint
open Finset
open scoped Classical
noncomputable section

abbrev Reserves {D : ℕ} (A : Finset (Fin D)) :=
  {R : Finset (Fin D) // R ⊆ A ∧ R.card = 3}

theorem reserves_nonempty {D : ℕ} {A : Finset (Fin D)} (ha : 3 ≤ A.card) :
    Nonempty (Reserves A) := by
  obtain ⟨R,sub,card⟩ := exists_subset_card_eq ha
  exact ⟨⟨R,sub,card⟩⟩

variable {Ω S : Type} [Fintype Ω] [Fintype S] [DecidableEq Ω] [DecidableEq S] {eps : ℝ}

/-- No independence of the events for distinct choices is needed. -/
theorem event_product [Nonempty S] (Good : Ω → S → Prop)
    (h : ∀ R, ∃ E : Finset Ω, ((univ \ E).card:ℝ)/Fintype.card Ω ≤ eps ∧
      ∀ q ∈ E, Good q R) :
    ∃ E' : Finset (Ω × S), ((univ \ E').card:ℝ)/Fintype.card (Ω × S) ≤ eps ∧
      ∀ q ∈ E', Good q.1 q.2 := by
  let E (R : S) := Classical.choose (h R)
  have he (R : S) : ((univ \ E R).card:ℝ)/Fintype.card Ω ≤ eps ∧
      ∀ q ∈ E R, Good q R := Classical.choose_spec (h R)
  let E' := univ.filter fun p : Ω × S => p.1 ∈ E p.2
  refine ⟨E',?_,fun p hp => (he p.2).2 p.1 (mem_filter.mp hp).2⟩
  have ident {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) :
      ((univ \ A).card:ℝ) = ∑ v : α, if v ∉ A then 1 else (0:ℝ) := by
    rw [sum_boole]
    congr 2
    ext v
    simp
  have count : ((univ \ E').card:ℝ) = ∑ R : S, ((univ \ E R).card:ℝ) := by
    rw [ident,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro R _
    rw [ident]
    simp [E']
  have hs : (0:ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  rw [count,Fintype.card_prod,Nat.cast_mul,← div_div, div_le_iff₀ hs,div_eq_mul_inv,sum_mul]
  have bound := sum_le_sum (s := univ) fun R _ => (he R).1
  simp only [div_eq_mul_inv,sum_const,card_univ,nsmul_eq_mul] at bound
  rw [mul_comm eps]
  exact bound

theorem reserve_product {D : ℕ} {A : Finset (Fin D)}
    (ha : 3 ≤ A.card) (Good : Ω → Reserves A → Prop)
    (h : ∀ R, ∃ E : Finset Ω, ((univ \ E).card:ℝ)/Fintype.card Ω ≤ eps ∧
      ∀ q ∈ E, Good q R) :
    ∃ E' : Finset (Ω × Reserves A),
      ((univ \ E').card:ℝ)/Fintype.card (Ω × Reserves A) ≤ eps ∧
      ∀ q ∈ E', Good q.1 q.2 := by
  letI := reserves_nonempty ha
  exact event_product Good h

end
end V6.Joint
