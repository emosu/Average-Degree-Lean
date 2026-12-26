import V6.JointEligible
import Mathlib.Tactic.Linarith
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}

/-- Many labels at one terminal support the target. -/
def support (L : Finset (Fin D)) (T : Fin D → Finset (Fin D)) (i : Fin D) :=
  L.filter fun d => i ∈ T d

def rich (L R : Finset (Fin D)) (T : Fin D → Finset (Fin D)) (b : ℕ) :=
  R.filter fun i => b < (support L T i).card

variable {L : Finset (Fin D)} {T : Fin D → Finset (Fin D)} {b r : ℕ}

theorem incidence (sub : ∀ d ∈ L, T d ⊆ R) (b : ℕ) :
    (∑ d ∈ L, (T d).card) ≤ (rich L R T b).card * L.card +
        (R.card-(rich L R T b).card) * b := by
  let H := rich L R T b
  have hr : H ⊆ R := filter_subset _ _
  have eq : (∑ d ∈ L, (T d).card) = ∑ i ∈ R, (support L T i).card := by
    calc
      _ = ∑ d ∈ L, ∑ i ∈ R, if i ∈ T d then 1 else (0:ℕ) := by
        apply sum_congr rfl
        intro d hd
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub d hd)]
        simp
      _ = _ := by rw [sum_comm]; simp [support, ← sum_filter]
  rw [eq, ← sum_sdiff hr,add_comm]
  refine Nat.add_le_add ?_ ?_
  · simpa only [smul_eq_mul] using (sum_le_card_nsmul H (fun i => (support L T i).card)
      L.card (fun _ _ => card_le_card (filter_subset _ _)))
  · have ub (i) (hi : i ∈ R \ H) : (support L T i).card ≤ b := by
      obtain ⟨ir,n⟩ := mem_sdiff.mp hi
      exact le_of_not_gt (fun h => n (mem_filter.mpr ⟨ir,h⟩))
    have eh : (R \ H).card = R.card - H.card := by
      have := card_sdiff_add_card_eq_card hr
      omega
    simpa only [eh,smul_eq_mul] using
      sum_le_card_nsmul (R \ H) (fun i => (support L T i).card) b ub

theorem two_rich (sub : ∀ d ∈ L, T d ⊆ R) (size : R.card = 3)
    (ht : ∀ d ∈ L, 2 ≤ (T d).card) (hb : 2*b < L.card) :
    2 ≤ (rich L R T b).card := by
  have a : L.card*2 ≤ ∑ d ∈ L, (T d).card := by
    simpa using (sum_le_sum (s := L) ht)
  have e := a.trans (incidence sub b)
  rw [size] at e
  by_contra h
  have hh : (rich L R T b).card = 0 ∨ (rich L R T b).card = 1 := by omega
  rcases hh with h|h <;> rw [h] at e <;> norm_num at e <;> omega

theorem many_rich (sub : ∀ d ∈ L, T d ⊆ R)
    (ht : ∀ d ∈ L, R.card ≤ r*(T d).card) (hb : 2*r*b < L.card) :
    R.card ≤ (2*r)*(rich L R T b).card := by
  have a : L.card * R.card ≤ r * ∑ d ∈ L, (T d).card := by
    simpa [mul_sum] using (sum_le_sum (s := L) ht)
  let z := (rich L R T b).card
  have bound : L.card*R.card ≤ r*(z*L.card + R.card*b) :=
    a.trans (Nat.mul_le_mul_left r ((incidence sub b).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)))
  have g := Nat.mul_le_mul_left R.card hb.le
  have e : L.card*R.card ≤ L.card*(2*r*z) := by nlinarith
  exact Nat.le_of_mul_le_mul_left e (by omega)

theorem rich_after (sub : ∀ d ∈ L, T d ⊆ R)
    (ht : ∀ d ∈ L, R.card ≤ r*(T d).card) (hb : 2*r*b < L.card)
    (hc : 4*r*K.card ≤ R.card) :
    R.card ≤ (4*r)*((rich L R T b) \ K).card := by
  have a := many_rich sub ht hb
  have c := le_card_sdiff K (rich L R T b)
  have d : (rich L R T b).card ≤ ((rich L R T b) \ K).card + K.card := by omega
  nlinarith [Nat.mul_le_mul_left (4*r) d]


end
end V6.Joint
