import V6.FDirectBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The direct estimate on actual preparation losses under the uniform
choices from a fixed inside sublist. No independence from the coloring
is needed for the choice of that sublist. -/
namespace V6.DCount.Direct
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x : V}
    {g d i j c : Fin D} {A O : Finset (Fin D)}

theorem mixed_point (hi : i ∈ P.missing x) (hj : j ∈ P.missing x)
    (hc : c ∉ P.missing x) (ji : j ≠ i) :
    (bad P x j c i {j,i}).card + (bad P x c i i {i,j}).card ≤ 2 :=
  (Nat.add_le_add (card_le_card (inside_outside hi hc ji.symm hj))
    (card_le_card (outside_inside hi hj hc ji))).trans (combined hi hc j)

theorem outside_point (hi : i ∈ P.missing x) (hj : j ∈ P.missing x)
    (hg : g ∉ P.missing x) (hd : d ∉ P.missing x) (ji : j ≠ i) :
    (bad P x g d i {i,j}).card ≤ 3 := by
  refine (card_le_card (both_outside hi hj hg hd ji)).trans ((card_union_le _ _).trans ?_)
  have same : (P.sweep x i d).missing x = P.missing x := by
    ext l; simp only [mem_missing,sweep_at_x]
  have h := combined (P:=P.sweep x i d) (i:=i) (c:=g) (x:=x)
    (by rwa [same]) (by rwa [same]) j
  have h1 := hit_one P x d i
  omega

private theorem double_const {b : ℕ} {F : Fin D → Fin D → ℕ}
    (h : ∀ i ∈ A, ∀ j ∈ A.erase i, F i j ≤ b) :
    (∑ i ∈ A, ∑ j ∈ A.erase i, F i j) ≤ A.card*(A.card-1)*b := by
  calc
    _ ≤ ∑ _i ∈ A, (A.card-1)*b := by
      apply sum_le_sum
      intro i hi
      have hh := sum_le_sum (s:=A.erase i) (h i hi)
      simpa only [sum_const,smul_eq_mul,card_erase_of_mem hi] using hh
    _ = _ := by rw [sum_const,smul_eq_mul,mul_assoc]

def mix (P : Color V D) (x : V) (A : Finset (Fin D)) (c : Fin D) : ℕ :=
  ∑ i ∈ A, ∑ j ∈ A.erase i, ((bad P x i c j {i,j}).card + (bad P x c i i {i,j}).card)

def outer (P : Color V D) (x : V) (A : Finset (Fin D)) (g d : Fin D) : ℕ :=
  ∑ i ∈ A, ∑ j ∈ A.erase i, (bad P x g d i {i,j}).card

theorem mix_count (sub : A ⊆ P.missing x) (hc : c ∉ P.missing x) :
    mix P x A c ≤ A.card*(A.card-1)*2 := by
  unfold mix
  simp_rw [sum_add_distrib]
  rw [Outside.reverse_order A (fun i j => (bad P x i c j {i,j}).card)]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  apply double_const
  intro i hi j hj
  exact mixed_point (sub hi) (sub (mem_erase.mp hj).2) hc (mem_erase.mp hj).1

theorem outer_count (sub : A ⊆ P.missing x)
    (hg : g ∉ P.missing x) (hd : d ∉ P.missing x) :
    outer P x A g d ≤ A.card*(A.card-1)*3 := by
  apply double_const
  intro i hi j hj
  exact outside_point (sub hi) (sub (mem_erase.mp hj).2) hg hd (mem_erase.mp hj).1

def cost (P : Color V D) (x : V) (A O : Finset (Fin D)) : ℝ :=
  (∑ c ∈ O, (mix P x A c:ℝ) / ((A.card:ℝ)-1)) +
  (∑ g ∈ O, ∑ d ∈ O.erase g, (outer P x A g d:ℝ) / ((A.card:ℝ)*(A.card-1)))

theorem direct_bound (sub : A ⊆ P.missing x) (ha : 2 ≤ A.card)
    (out : Disjoint O (P.missing x)) :
    cost P x A O ≤ 2*(P.missing x).card*(O.card:ℝ) + 3*(O.card:ℝ)*(O.card-1) := by
  have hp : (2:ℝ) ≤ A.card := by exact_mod_cast ha
  have ap : 0 < (A.card:ℝ) := by linarith
  have aq : 0 < (A.card:ℝ)-1 := by linarith
  unfold cost
  apply add_le_add
  · calc
      _ ≤ ∑ _c ∈ O, 2*((P.missing x).card:ℝ) := by
        refine sum_le_sum fun c hc => ?_
        apply (div_le_iff₀ aq).mpr
        have h := Nat.cast_le (α:=ℝ) |>.mpr (mix_count sub (disjoint_left.mp out hc))
        rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ A.card),Nat.cast_one,
          Nat.cast_ofNat] at h
        have sl : (A.card:ℝ) ≤ (P.missing x).card := by exact_mod_cast card_le_card sub
        linarith only [h,mul_le_mul_of_nonneg_right sl aq.le]
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  · calc
      _ ≤ ∑ _g ∈ O, 3*((O.card:ℝ)-1) := by
        apply sum_le_sum
        intro g hg
        calc
          _ ≤ ∑ _d ∈ O.erase g, (3:ℝ) := by
            refine sum_le_sum fun d hd => ?_
            apply (div_le_iff₀ (mul_pos ap aq)).mpr
            have h := Nat.cast_le (α:=ℝ) |>.mpr (outer_count sub (disjoint_left.mp out hg)
              (disjoint_left.mp out (mem_erase.mp hd).2))
            rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ A.card),Nat.cast_one,
              Nat.cast_ofNat] at h
            linarith only [h]
          _ = _ := by
            rw [sum_const,nsmul_eq_mul,card_erase_of_mem hg,
                Nat.cast_sub (card_pos.mpr ⟨g,hg⟩ : 1 ≤ O.card),Nat.cast_one,mul_comm]
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem direct_actual (sub : A ⊆ P.missing x) (ha : 2 ≤ A.card) (e : Fin D) :
    cost P x A (P.outside x e) ≤ 2*(P.missing x).card*((P.outside x e).card:ℝ) +
      3*((P.outside x e).card:ℝ)*((P.outside x e).card-1) := by
  apply direct_bound sub ha
  exact disjoint_left.mpr fun _ h hm => (mem_filter.mp h).2.1 (mem_missing.mp hm)

end
end V6.DCount.Direct
