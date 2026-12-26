import V6.RetainPost

/-! A linear expression for the cost of the two post-table sweeps under
unrestricted inside draws. -/
namespace V6.DCount.Dispatch
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {A O : Finset (Fin D)}

abbrev Charge (D : ℕ) := Fin D → Fin D → Fin D → Fin D → ℝ

def fullCost (A O : Finset (Fin D)) (L : Charge D) : ℝ :=
  (∑ g ∈ A, ∑ d ∈ A.erase g, L g d g d) +
  (∑ c ∈ O, ∑ i ∈ A,
    ((∑ j ∈ A.erase i, L i c i j) / ((A.card:ℝ)-1) +
     (∑ j ∈ A.erase i, L c i i j) / ((A.card:ℝ)-1))) +
  (∑ g ∈ O, ∑ d ∈ O.erase g,
    (∑ i ∈ A, ∑ j ∈ A.erase i, L g d i j) / ((A.card:ℝ)*(A.card-1)))

theorem fullCost_add (A O : Finset (Fin D)) (L T : Charge D) :
    fullCost A O (fun g d i j => L g d i j + T g d i j) =
      fullCost A O L + fullCost A O T := by
  simp only [fullCost,sum_add_distrib,add_div]
  ring

theorem sum_fullCost {X : Type*} (A O : Finset (Fin D)) (S : Finset X) (f : X → Charge D) :
    (∑ z ∈ S, fullCost A O (f z)) =
      fullCost A O (fun g d i j => ∑ z ∈ S, f z g d i j) := by
  induction S using Finset.induction_on with
  | empty => simp [fullCost]
  | @insert z S n ih =>
    simp only [sum_insert n,ih]
    exact (fullCost_add A O _ _).symm

theorem fullCost_mono {L T : Charge D} (size : 1 ≤ A.card)
    (le : ∀ g d i j, L g d i j ≤ T g d i j) :
    fullCost A O L ≤ fullCost A O T := by
  have one : 0 ≤ (A.card:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast size)
  have two := mul_nonneg (Nat.cast_nonneg A.card) one
  unfold fullCost
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le _ _ _ _
  · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => add_le_add
      (div_le_div_of_nonneg_right (sum_le_sum fun _ _ => le _ _ _ _) one)
      (div_le_div_of_nonneg_right (sum_le_sum fun _ _ => le _ _ _ _) one)
  · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => div_le_div_of_nonneg_right
      (sum_le_sum fun _ _ => sum_le_sum fun _ _ => le _ _ _ _) two

variable [Fintype V]

def openCost (P : Color V D) (x : V) (e : Fin D) : Charge D := fun g d l m =>
  ∑ c ∈ ((P.outside x e).erase g).erase d,
    ((Late.lost (post P x g d l m) x c m l).card:ℝ)

def rowCost (P : Color V D) (x z : V) (e : Fin D) : Charge D :=
  fun g d l m => ((lateSet P x z e g d l m).card:ℝ)

theorem sum_rowCost (P : Color V D) (x : V) (e : Fin D) (S : Finset V) (size : 1 ≤ A.card) :
    (∑ z ∈ S, fullCost A O (rowCost P x z e)) ≤ fullCost A O (openCost P x e) := by
  rw [sum_fullCost A O S (fun z => rowCost P x z e)]
  refine fullCost_mono size fun g d i j => ?_
  simp only [openCost,rowCost,← Nat.cast_sum]
  exact Nat.cast_le.mpr (late_sum P x e g d i j S)

end
end V6.DCount.Dispatch