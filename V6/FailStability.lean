import V6.FailLevel
import V6.DSpend
namespace V6.Persist
open Color Row Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
  {x y z v u t : V} {e a i c ξ : Fin D} {j l : ℕ} {fixed : Bool}
  {A I H O W F : Finset (Fin D)}

def countZ (P : Color V D) (x y : V) (e : Fin D) (A : Finset (Fin D)) (j : ℕ) :=
  ((P.failures x y e false A A j).card:ℝ)

def damage (P : Color V D) (x y : V) (e : Fin D) (A : Finset (Fin D)) (j : ℕ) (i c : Fin D) :=
  (((P.failures x y e false A A (j+1)) \
    (P.sweep x i c).failures x y e false A A j).card:ℝ)

theorem damage_sum (P : Color V D) (x y : V) (e : Fin D) (A : Finset (Fin D)) (j : ℕ) :
    (∑ i ∈ A, ∑ c ∈ Aᶜ, damage P x y e A j i c) ≤ 2*(D:ℝ)*((A.card:ℝ)+Aᶜ.card) := by
  let Z := P.failures x y e false A A (j+1)
  let bad (i c : Fin D) (z : V) : ℝ := if z ∈ (P.sweep x i c).failures x y e false A A j then 0 else 1
  have per (z : V) (hz : z ∈ Z) :
      ∑ i ∈ A, ∑ c ∈ Aᶜ, bad i c z ≤ 2*((A.card:ℝ)+Aᶜ.card) := by
    obtain ⟨a,ed,ns,_⟩ := (mem_filter.mp hz).2
    obtain ⟨W,fw⟩ := choose_witness ns
    let K := insert a W
    have sz : K.card ≤ 2 := by
      rcases fw with ⟨_,rfl⟩|⟨_,b,rfl,_⟩
      · simp [K]
      · exact (card_insert_le _ _).trans (by simp)
    let g (c : Fin D) := if c ∈ K then (1:ℝ) else 0
    have cap (B : Finset (Fin D)) : ∑ i ∈ B, g i ≤ 2 := by
      simp only [g,sum_boole,filter_mem_eq_inter]
      exact_mod_cast (card_le_card inter_subset_right).trans sz
    have aux (i : Fin D) (hi : i ∈ A) (c : Fin D) (hc : c ∈ Aᶜ) : bad i c z ≤ g i + g c := by
      by_cases ch : c ∈ K
      · simp only [bad,g,if_pos ch]; split_ifs <;> norm_num
      by_cases ih : i ∈ K
      · simp only [bad,g,if_pos ih,if_neg ch]; split_ifs <;> norm_num
      simp only [K,mem_insert,not_or] at ih ch
      have st : Stage P (P.sweep x i c) x A ((A \ A) ∪ W) {i} {c} 1 2 :=
        ⟨Off.sweep _ _ (by simp) (by simp),singleton_subset_iff.mpr hi,
          by simp [mem_compl.mp hc],by simp [ih.2],by simp [ch.2],by simp,by simp⟩
      have ok := unbounded fw ed st (by simp [Ne.symm ih.1,Ne.symm ch.1])
      simp [bad,ok,g,K,ih,ch]
    have u := sum_le_sum fun i hi => sum_le_sum (aux i hi)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at u
    linarith only [u,mul_le_mul_of_nonneg_left (cap Aᶜ) (Nat.cast_nonneg (α:=ℝ) A.card),
      mul_le_mul_of_nonneg_left (cap A) (Nat.cast_nonneg (α:=ℝ) Aᶜ.card)]
  have eq (i c : Fin D) : damage P x y e A j i c = ∑ z ∈ Z, bad i c z := by
    unfold damage bad
    simp only [show ∀ p : Prop, ∀ [Decidable p], (if p then (0:ℝ) else 1) = if ¬p then 1 else 0 by intro p _; by_cases h : p <;> simp [h], sum_boole]
    congr 2
    ext
    simp [Z]
  simp only [eq]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  have q := sum_le_sum per
  rw [sum_const,nsmul_eq_mul] at q
  have cap : (Z.card:ℝ) ≤ D := Nat.cast_le.mpr (failure_cap _ _ _ _ _ _ _ _)
  refine q.trans ((mul_le_mul_of_nonneg_right cap (by positivity)).trans_eq ?_)
  ring

end
end V6.Persist