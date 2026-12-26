import V6.JointFour
import Mathlib.Tactic.Linarith

/-! Charge ordered pairs of distinct labels to the palettes of representative
edges. Counting the diagonals separately gives the explicit bound 2b+1. -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D : ℕ} {P : Color V D} {x y z w v t u : V}
    {i j k c δ : Fin D} {K R : Finset (Fin D)} {E : Finset (V × V)}

variable {b : ℕ} {B : V × V → Finset (Fin D)} {label : V × V → Fin D}

theorem cover_pairs (R : Finset (Fin D)) (K : Fin D → Finset (Fin D))
    (size : ∀ i ∈ R, (K i).card ≤ b)
    (cover : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → j ∈ K i ∨ i ∈ K j) :
    R.card ≤ 2*b+1 := by
  by_cases emp : R.card = 0
  · omega
  let f (i j : Fin D) : ℕ := if j ∈ K i then 1 else 0
  have total : (∑ i ∈ R, ∑ j ∈ R, f i j) ≤ R.card*b := by
    calc
      _ ≤ ∑ _i ∈ R, b := by
        refine sum_le_sum fun i hi => ?_
        unfold f
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact (card_le_card (show R.filter (fun j => j ∈ K i) ⊆ K i from
          fun _ h => (mem_filter.mp h).2)).trans (size i hi)
      _ = _ := by simp
  have diagonal (i) (hi : i ∈ R) :
      (∑ j ∈ R, if i = j then 1 else (0:ℕ)) = 1 := by simp [hi]
  have term (i) (hi : i ∈ R) (j) (hj : j ∈ R) :
      1 ≤ (if i = j then 1 else (0:ℕ)) + f i j + f j i := by
    by_cases eq : i=j
    · rw [if_pos eq]; omega
    rcases cover i hi j hj eq with h|h <;> unfold f <;> rw [if_pos h] <;> omega
  have sum := sum_le_sum (s:=R) fun i hi => sum_le_sum (term i hi)
  simp only [sum_add_distrib] at sum
  have rev : (∑ i ∈ R, ∑ j ∈ R, f j i) = ∑ i ∈ R, ∑ j ∈ R, f i j := sum_comm
  have diag : (∑ i ∈ R, ∑ j ∈ R, if i = j then 1 else (0:ℕ)) = ∑ _i ∈ R, 1 := sum_congr rfl diagonal
  rw [rev,diag] at sum
  simp only [sum_const,nsmul_eq_mul,mul_one] at sum
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero emp)
  nlinarith only [sum,total]

theorem labels_bound (size : ∀ p ∈ E, (B p).card ≤ b)
    (cover : ∀ p ∈ E, ∀ q ∈ E, label p ≠ label q →
      label q ∈ B p ∨ label p ∈ B q) :
    (E.image label).card ≤ 2*b+1 := by
  let R := E.image label
  have choose (i) (hi : i ∈ R) := mem_image.mp hi
  let K (i : Fin D) := if hi : i ∈ R then B (choose i hi).choose else ∅
  apply cover_pairs R K
  · intro i hi
    rw [show K i = B (choose i hi).choose from dif_pos hi]
    exact size _ (choose i hi).choose_spec.1
  intro i hi j hj ij
  obtain ⟨pi,eqi⟩ := (choose i hi).choose_spec
  obtain ⟨pj,eqj⟩ := (choose j hj).choose_spec
  have c := cover _ pi _ pj (by rwa [eqi,eqj])
  simpa only [K,dif_pos hi,dif_pos hj,eqi,eqj] using c

theorem edges_bound (E : Finset (V × V)) (label : V × V → Fin D)
    (three : ∀ i ∈ E.image label, (E.filter fun p => label p = i).card ≤ 3) :
    E.card ≤ 3*(E.image label).card := by
  have sub : E ⊆ (E.image label).biUnion (fun i => E.filter fun p => label p = i) :=
    fun p hp => mem_biUnion.mpr ⟨label p,mem_image_of_mem label hp,mem_filter.mpr ⟨hp,rfl⟩⟩
  calc
    _ ≤ (∑ i ∈ E.image label, (E.filter fun p => label p = i).card) :=
      (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _i ∈ E.image label, 3 := sum_le_sum three
    _ = _ := by simp [mul_comm]

theorem directed_bound {A : Finset (V × V)} (h : E.card ≤ 3*(E.image label).card)
    (sub : ∀ p ∈ A, p ∈ E ∨ (p.2,p.1) ∈ E) :
    A.card ≤ 6*(E.image label).card := by
  have s : A ⊆ E ∪ E.image Prod.swap := by
    intro p hp
    rcases sub p hp with l|r
    · exact mem_union_left _ l
    exact mem_union_right _ (mem_image.mpr ⟨(p.2,p.1),r,rfl⟩)
  have q := (card_le_card s).trans (card_union_le _ _)
  have c : (E.image Prod.swap).card ≤ E.card := card_image_le
  omega

end
end V6.Joint
