import V6.InitialRaw
import V6.FSaving
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {l : V → ℝ} {B : ℝ}
open Row Row.Retain
variable {β : Fin D} {U : Finset (Fin D)}

variable {S : Finset V} {W : V → Finset (Fin D)} {A : V → Fin D}
    {d₀ : ℝ} {k n : ℕ}

/-- Actual terminal multiplicities in the first loss of the table. -/
def hits (P : Color V D) (x y : V) (e : Fin D) (W : V → Finset (Fin D))
    (A : V → Fin D) (z t : V) (d : Fin D) :=
  univ.filter fun g => (t,g,d) ∈ triples P x y z (W z) (A z) e

def multiplicity (P : Color V D) (x y : V) (e : Fin D) (W : V → Finset (Fin D))
    (A : V → Fin D) (S : Finset V) (d : Fin D) (t : V) : ℝ :=
  ∑ z ∈ S, ((hits P x y e W A z t d).card : ℝ)

theorem hits_bound (P : Color V D) (x y : V) (e : Fin D) (W : V → Finset (Fin D))
    (A : V → Fin D) (z t : V) (d : Fin D) :
    (hits P x y e W A z t d).card ≤ D - 12 := by
  by_cases h : 12 ≤ (P.missing t).card
  · have sub : hits P x y e W A z t d ⊆ (P.missing t)ᶜ := by
      intro g hg
      obtain ⟨w,ev⟩ := (mem_filter.mp (mem_filter.mp hg).2).2.2
      exact mem_compl.mpr fun hm => mem_missing.mp hm ⟨w,P.symm ev.wt⟩
    refine (card_le_card sub).trans ?_
    rw [card_compl,Fintype.card_fin]
    omega
  have hh : hits P x y e W A z t d = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨g,hg⟩
    exact h (mem_filter.mp (mem_filter.mp hg).2).2.1
  rw [hh,card_empty]; omega

set_option maxHeartbeats 500000
theorem count_hits (P : Color V D) (x y : V) (e : Fin D) (W : V → Finset (Fin D))
    (A : V → Fin D) (z : V) :
    (∑ d ∈ P.outside x e, ∑ t, ((hits P x y e W A z t d).card:ℝ)) ≤
    (triples P x y z (W z) (A z) e).card := by
  let T := triples P x y z (W z) (A z) e
  have eq : (∑ p : V × Fin D × Fin D, if p ∈ T then (1 : ℝ) else 0) = (T.card:ℝ) := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]; simp
  have sm (d) : 0 ≤ ∑ t, ((hits P x y e W A z t d).card:ℝ) :=
    sum_nonneg fun t _ => Nat.cast_nonneg _
  refine (sum_le_sum_of_subset_of_nonneg (f := fun d => ∑ t, ((hits P x y e W A z t d).card:ℝ))
    (subset_univ (P.outside x e)) (fun i _ _ => sm i)).trans ?_
  rw [← eq, Fintype.sum_prod_type, sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro g _
  unfold hits T
  rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one]

theorem sum_multiplicity (P : Color V D) (x y : V) (e : Fin D) (W : V → Finset (Fin D))
    (A : V → Fin D) (S : Finset V) :
    (∑ d ∈ P.outside x e, ∑ t, multiplicity P x y e W A S d t) ≤
    ∑ z ∈ S, ((triples P x y z (W z) (A z) e).card:ℝ) := by
  unfold multiplicity
  simp_rw [show ∀ d, (∑ t, ∑ z ∈ S, ((hits P x y e W A z t d).card:ℝ)) =
    ∑ z ∈ S, ∑ t, ((hits P x y e W A z t d).card:ℝ) from fun d => sum_comm]
  rw [sum_comm]
  exact sum_le_sum fun z _ => count_hits P x y e W A z

end
end V6.DCount.Initial
