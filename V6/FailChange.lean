import V6.FailStability
namespace V6.Persist
open Color Row Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
  {x y z v u t : V} {e a i c ξ : Fin D} {j l : ℕ} {fixed : Bool}
  {A I H O W F : Finset (Fin D)}

theorem decrease (P : Color V D) (x y : V) (e : Fin D) (A : Finset (Fin D)) (j : ℕ) (i c : Fin D) :
    countZ P x y e A (j+1) ≤ countZ (P.sweep x i c) x y e A (j+1) +
    ((countZ (P.sweep x i c) x y e A j - countZ (P.sweep x i c) x y e A (j+1)) +
     damage P x y e A j i c) := by
  have u : (P.failures x y e false A A (j+1)).card -
      ((P.sweep x i c).failures x y e false A A j).card ≤
      ((P.failures x y e false A A (j+1)) \ (P.sweep x i c).failures x y e false A A j).card :=
    le_card_sdiff _ _
  have hh := Nat.sub_le_iff_le_add.mp u
  unfold countZ damage
  rw [← add_assoc,add_sub_cancel]
  exact_mod_cast (by omega : (P.failures x y e false A A (j+1)).card ≤
    ((P.sweep x i c).failures x y e false A A j).card +
    ((P.failures x y e false A A (j+1)) \ (P.sweep x i c).failures x y e false A A j).card)

def diff (P : Color V D) (x y : V) (e : Fin D) (A : Finset (Fin D)) (j : ℕ) (i c : Fin D) :=
  |countZ P x y e A (j+1) - countZ (P.sweep x i c) x y e A (j+1)|

theorem abs_change (h : P.Blank x y) (hi : P.miss x i) (e c : Fin D)
    (A : Finset (Fin D)) (j : ℕ) :
    mean (fun q : Space P x y => diff q.val x y e A j i c) ≤
    2*((mean (fun q : Space P x y => countZ q.val x y e A j) -
        mean (fun q : Space P x y => countZ q.val x y e A (j+1))) +
        mean (fun q : Space P x y => damage q.val x y e A j i c)) := by
  let F (q : Space P x y) := countZ q.val x y e A j
  let H (q : Space P x y) := countZ q.val x y e A (j+1)
  let B (q : Space P x y) := damage q.val x y e A j i c
  let r := perm h hi c
  let W (q : Space P x y) := (F (r q)-H (r q))+B q
  have pos (q) : 0 ≤ W q := by
    have u : H (r q) ≤ F (r q) := Nat.cast_le.mpr (card_le_card (monotone _ _ _ _ _ _ _ _))
    exact add_nonneg (sub_nonneg.mpr u) (Nat.cast_nonneg _)
  have per (q : Space P x y) : diff q.val x y e A j i c ≤ W q + W (r q) := by
    have u : H q ≤ H (r q)+W q := decrease _ _ _ _ _ _ _ _
    have v : H (r q) ≤ H (r (r q))+W (r q) := decrease _ _ _ _ _ _ _ _
    have eq : r (r q) = q := step_inv h hi c q
    rw [eq] at v
    change |H q - H (r q)| ≤ _
    exact abs_le.mpr ⟨by linarith only [v,pos q],by linarith only [u,pos (r q)]⟩
  have u := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun q _ => per q)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Space P x y)))
  rw [sum_add_distrib,Equiv.sum_comp r W] at u
  have eq : ∑ q, W q = (∑ q, F q) - (∑ q, H q) + ∑ q, B q := by
    unfold W
    rw [sum_add_distrib,sum_sub_distrib,Equiv.sum_comp r F,Equiv.sum_comp r H]
  rw [eq] at u
  change _ ≤ 2*((mean F-mean H)+mean B)
  refine u.trans_eq ?_
  unfold mean
  ring

end
end V6.Persist