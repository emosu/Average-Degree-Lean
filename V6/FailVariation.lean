import V6.FailChange
import V6.ForcedWitness
namespace V6.Persist
open Color Row Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
  {x y z v u t : V} {e a i c ξ : Fin D} {j l : ℕ} {fixed : Bool}
  {A I H O W F : Finset (Fin D)}

def variation (P : Color V D) (x y : V) (e : Fin D) (A : Finset (Fin D)) (j : ℕ) :=
  ∑ i ∈ A, ∑ c ∈ Aᶜ, mean (fun q : Space P x y => diff q.val x y e A j i c)

theorem change_sum (h : P.Blank x y) (ha : A = P.missing x)
    (e : Fin D) (j : ℕ) :
    variation P x y e A j ≤
      2*((A.card:ℝ)*Aᶜ.card*(mean (fun q : Space P x y => countZ q.val x y e A j) -
      mean (fun q : Space P x y => countZ q.val x y e A (j+1))) +
      2*D*((A.card:ℝ)+Aᶜ.card)) := by
  have d : (∑ i ∈ A, ∑ c ∈ Aᶜ,
      mean (fun q : Space P x y => damage q.val x y e A j i c)) ≤
      2*(D:ℝ)*((A.card:ℝ)+Aᶜ.card) := by
    have m := mean_le_const (Ω:=Space P x y) fun q =>
      damage_sum q.val x y e A j
    rw [mean_finsum A (fun (q : Space P x y) i => ∑ c ∈ Aᶜ, damage q.val x y e A j i c)] at m
    refine le_trans (le_of_eq ?_) m
    exact sum_congr rfl fun i _ =>
      (mean_finsum Aᶜ (fun q : Space P x y => fun c => damage q.val x y e A j i c)).symm
  have bound := sum_le_sum (s:=A) fun i hi =>
    sum_le_sum (s:=Aᶜ) fun c _ => abs_change h (mem_missing.mp (ha ▸ hi)) e c A j
  refine bound.trans ?_
  simp only [← mul_sum, sum_add_distrib, sum_const,nsmul_eq_mul]
  linarith only [d]

theorem span (h : P.Blank x y) (e : Fin D) (A : Finset (Fin D)) (j : ℕ) :
    ((P.missing x).card:ℝ) ≤ countZ P x y e A j ∧ countZ P x y e A j ≤ D :=
  ⟨Nat.cast_le.mpr (by rw [← marks_card h]; exact card_le_card (marks_subset_failures _ _ _ _ _ _ _)),
   Nat.cast_le.mpr (failure_cap _ _ _ _ _ _ _ _)⟩

theorem change_cap (h : P.Blank x y) (ha : A = P.missing x) (e : Fin D) (j : ℕ) :
    variation P x y e A j ≤ (A.card:ℝ)*Aᶜ.card*Aᶜ.card := by
  have each (i : Fin D) (hi : i ∈ A) (c : Fin D) :
      mean (fun q : Space P x y => diff q.val x y e A j i c) ≤ (Aᶜ.card:ℝ) := by
    refine mean_le_const fun q => ?_
    have u := span (h.transfer q.property.1) e A (j+1)
    have mi : P.miss x i := mem_missing.mp (ha ▸ hi)
    have v := span (h.transfer (step h mi c q).property.1) e A (j+1)
    rw [DCount.space_A,← ha] at u v
    have cd : (Aᶜ.card:ℝ)+A.card = D := by exact_mod_cast (show Aᶜ.card+A.card=D by simp)
    change |countZ q.val x y e A (j+1) -
        countZ (step h mi c q).val x y e A (j+1)| ≤ _
    exact abs_le.mpr ⟨by linarith only [cd,u.1,v.2],by linarith only [cd,v.1,u.2]⟩
  refine (sum_le_sum (s:=A) fun i hi => sum_le_sum (s:=Aᶜ) fun c _ => each i hi c).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,mul_assoc]

end
end V6.Persist