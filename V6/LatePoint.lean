import V6.LateCharge
import V6.Lemma41
namespace V6.DCount.Late
open Color Finset Dispatch
open scoped Classical
noncomputable section
variable {D : ℕ} {A O : Finset (Fin D)} {c : Fin D}

theorem algebra (k o D b : ℝ) (sz : k+o=D-2) (hk : 2 ≤ k) :
    b + o*(b/(k-1)+b/(k-1)) + o*(o-1)*(b/(k*(k-1))) =
    (D-2)*(D-3)*(b/(k*(k-1))) := by
  have hp : 0 < k := by linarith
  have hq : 0 < k-1 := by linarith
  rw [← sz,show D-3 = k+o-1 by linarith]
  field_simp
  ring

theorem charge_eq (size : A.card + O.card + 1 = D) (hk : 2 ≤ A.card)
    (hc : c ∈ O) (ha : c ∉ A) (b : Fin D → Fin D → ℝ) :
    fullCost A O (charge c b) =
    ((D:ℝ)-2)*(D-3)*(total A b / ((A.card:ℝ)*(A.card-1))) := by
  have z : (A.card:ℝ) + (O.erase c).card = (D:ℝ)-2 := by
    rw [card_erase_of_mem hc,Nat.cast_sub (card_pos.mpr ⟨_,hc⟩),Nat.cast_one]
    have h : (A.card:ℝ) + O.card + 1 = D := by exact_mod_cast size
    linarith
  unfold fullCost
  rw [charge_in ha,charge_mix ha]
  change _ + (∑ g ∈ O, ∑ d ∈ O.erase g, total A (charge c b g d) / ((A.card:ℝ)*(A.card-1))) = _
  rw [charge_out]
  exact algebra _ _ _ _ z (by exact_mod_cast hk)

variable {V : Type} [Fintype V]
def cost (P : Color V D) (x : V) (O : Finset (Fin D)) : Charge D :=
  fun g d l m => ∑ c ∈ (O.erase g).erase d, ((lost P x c m l).card:ℝ)

theorem cost_split (P : Color V D) (x : V) (O : Finset (Fin D)) :
    cost P x O = fun g d l m => ∑ c ∈ O,
      charge c (fun i j => ((lost P x c j i).card:ℝ)) g d l m := by
  funext g d l m
  have he : (O.erase g).erase d = O.filter fun c => ¬(c=g ∨ c=d) := by
    ext c
    simp only [mem_erase,mem_filter]
    tauto
  unfold cost
  rw [he,sum_filter]
  exact sum_congr rfl fun c _ => by by_cases h : c=g ∨ c=d <;> simp only [charge,if_pos,if_neg,h,not_true_eq_false,not_false_eq_true,if_false,if_true]

theorem point (P : Color V D) (x : V) (size : A.card + O.card + 1 = D)
    (hk : 2 ≤ A.card) (dis : Disjoint O A) :
    fullCost A O (cost P x O) =
      ((D:ℝ)-2)*(D-3)*∑ c ∈ O, score P x c A := by
  rw [cost_split, ← sum_fullCost A O O
    (fun c => charge c (fun i j => ((lost P x c j i).card:ℝ))), mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [charge_eq size hk hc (disjoint_left.mp dis hc)]
  unfold total
  rw [reverse_score]


end
end V6.DCount.Late
