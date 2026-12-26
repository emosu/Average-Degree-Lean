import V6.LateMean
namespace V6.DCount.Late
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {k : ℕ}

open Loss

theorem pairs_eq {α : Type} [DecidableEq α] (I : Finset α) (b : α → α → ℝ) :
    pairSum (fun i j : I => b i j) = ∑ i ∈ I, ∑ j ∈ I.erase i, b i j := by
  unfold pairSum
  simp only [Subtype.ext_iff]
  have h (f : α → ℝ) : (∑ i : I, f i) = ∑ i ∈ I, f i :=
    (sum_subtype I (fun _ => Iff.rfl) f).symm
  rw [h (fun i => ∑ j : I, if i = j.val then 0 else b i j)]
  refine sum_congr rfl fun i hi => ?_
  rw [h (fun j => if i = j then 0 else b i j)]
  rw [← add_sum_erase _ _ hi]
  rw [if_pos rfl, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  rw [if_neg (Ne.symm (mem_erase.mp hj).1)]

theorem score_eq (P : Color V D) (x : V) (c : Fin D) (I : Finset (Fin D)) :
    score P x c I = (∑ i ∈ I, ∑ j ∈ I.erase i, ((lost P x c i j).card:ℝ)) /
      ((I.card:ℝ)*(I.card-1)) := by
  unfold score pairMean
  rw [pairs_eq I (fun i j => ((lost P x c i j).card:ℝ))]
  simp only [Loss.norm,Loss.d,Fintype.card_coe]

theorem reverse_score (P : Color V D) (x : V) (c : Fin D) (I : Finset (Fin D)) :
    (∑ i ∈ I, ∑ j ∈ I.erase i, ((lost P x c j i).card:ℝ)) /
      ((I.card:ℝ)*(I.card-1)) = score P x c I := by
  rw [← pairs_eq I (fun i j => ((lost P x c j i).card:ℝ))]
  unfold score
  rw [← pairMean_comm (fun i j : I => ((lost P x c i j).card:ℝ))]
  simp only [pairMean,Loss.norm,Loss.d,Fintype.card_coe]


end
end V6.DCount.Late
