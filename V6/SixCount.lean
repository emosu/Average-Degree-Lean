import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Six sets of missing colors in Lemma 3.4. This version counts all ordered
pairs, including the diagonal. For a fixed color in r sets the contribution
is r², and the inequality r² + 12 ≥ 7r is sharp at r = 3 and r = 4.
-/
namespace V6.Arms
open Finset
open scoped Classical

variable {D : ℕ}

private theorem lower_count (K : Finset (Fin D)) (J : Fin 6 → Finset (Fin D))
    (sub : ∀ i, J i ⊆ K) :
    7 * (∑ i, (J i).card) ≤ (∑ i, ∑ j, (J i ∩ J j).card) + 12*K.card := by
  let f (i : Fin 6) (r : Fin D) : ℕ := if r ∈ J i then 1 else 0
  have row (i) : (J i).card = ∑ r ∈ K, f i r := by
    unfold f
    rw [sum_boole]
    simp [filter_mem_eq_inter, inter_eq_right.mpr (sub i)]
  have pair (i j) : (J i ∩ J j).card = ∑ r ∈ K, f i r * f j r := by
    have h : J i ∩ J j ⊆ K := inter_subset_left.trans (sub i)
    calc
      _ = ∑ r ∈ K, if r ∈ J i ∩ J j then 1 else 0 := by
        rw [sum_boole]
        rw [filter_mem_eq_inter, inter_eq_right.mpr h, Nat.cast_id]
      _ = _ := by
        refine sum_congr rfl fun r _ => ?_
        by_cases hi : r ∈ J i <;> simp [f,hi]
  have aux (i : Fin 6) :
      (∑ j, ∑ r ∈ K, f i r * f j r) = ∑ r ∈ K, ∑ j, f i r * f j r := sum_comm
  simp_rw [row,pair,aux]
  rw [sum_comm, sum_comm (f := fun i r => ∑ j, f i r * f j r),
    mul_sum, mul_comm 12, show K.card * 12 = ∑ _ ∈ K, (12:ℕ) by simp, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [← sum_mul_sum]
  have quad (n : ℕ) : 7*n ≤ n*n + 12 := by
    by_cases hl : n ≤ 3
    · nlinarith
    · nlinarith
  exact quad _

/-- At most one uncharged common color per pair is incompatible with six
low-degree terminals. -/
theorem six_count (K : Finset (Fin D)) (J : Fin 6 → Finset (Fin D)) (d : Fin 6 → ℕ)
    (charged : Fin 6 → Fin 6 → Fin D → Prop)
    (sub : ∀ i, J i ⊆ K)
    (unique : ∀ i j k r, i ≠ j → i ≠ k → r ∈ J j → r ∈ J k →
      charged i j r → charged i k r → j = k)
    (pair : ∀ i j, i ≠ j → ∀ r s, r ∈ J i ∩ J j → s ∈ J i ∩ J j →
      ¬ charged i j r → ¬ charged j i r → ¬ charged i j s → ¬ charged j i s → r = s)
    (small : ∀ i, K.card ≤ (J i).card + d i ∧ 3*d i < D)
    (size : 3*K.card ≥ 2*D + 7) : False := by
  let A (i j : Fin 6) := (J i ∩ J j).filter fun r => i ≠ j ∧ charged i j r
  have row (i) : (∑ j, (A i j).card) ≤ (J i).card := by
    have dis : Set.PairwiseDisjoint (↑(univ : Finset (Fin 6)) : Set (Fin 6)) (A i) := by
      intro j _ k _ ne
      apply disjoint_left.mpr
      intro r hr hk
      obtain ⟨h,ij,hj⟩ := mem_filter.mp hr
      obtain ⟨g,ik,hl⟩ := mem_filter.mp hk
      exact ne (unique i j k r ij ik (mem_inter.mp h).2 (mem_inter.mp g).2 hj hl)
    rw [← card_biUnion dis]
    apply card_le_card
    intro r hr
    obtain ⟨j,_,a⟩ := mem_biUnion.mp hr
    exact (mem_inter.mp (mem_filter.mp a).1).1
  have upper (i j : Fin 6) : (J i ∩ J j).card ≤
      (A i j).card + (A j i).card + (if i = j then (J i).card else 1) := by
    by_cases hn : i = j
    · subst j
      simp
    rw [if_neg hn]
    let U := J i ∩ J j
    let B := A i j ∪ A j i
    have rem : (U \ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro r hr s hs
      have no {w} (hw : w ∈ U \ B) :
          w ∈ J i ∩ J j ∧ ¬ charged i j w ∧ ¬ charged j i w := by
        obtain ⟨u,b⟩ := mem_sdiff.mp hw
        exact ⟨u, fun c => b (mem_union.mpr (.inl (mem_filter.mpr ⟨u,hn,c⟩))),
          fun c => b (mem_union.mpr (.inr (mem_filter.mpr
            ⟨mem_inter.mpr (mem_inter.mp u).symm,Ne.symm hn,c⟩)))⟩
      obtain ⟨hr,h₁,h₂⟩ := no hr
      obtain ⟨hs,h₃,h₄⟩ := no hs
      exact pair i j hn r s hr hs h₁ h₂ h₃ h₄
    have h : U ⊆ B ∪ (U \ B) := by
      intro r hr
      by_cases hb : r ∈ B
      · exact mem_union.mpr (.inl hb)
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hr,hb⟩))
    exact (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) rem))
  have diag (i : Fin 6) :
      (∑ j : Fin 6, if i = j then (J i).card else 1) = (J i).card + 5 := by
    rw [sum_ite]
    have hf : (univ.filter fun j => i ≠ j) = univ.erase i := by
      ext j
      simp [ne_comm]
    have he : (univ.filter fun j => i = j) = {i} := by ext j; simp [eq_comm]
    simp [he,hf,card_erase_of_mem]
  have h1 := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => upper i j
  simp only [sum_add_distrib,diag,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
  rw [sum_comm (f := fun i j => (A j i).card)] at h1
  have h2 := sum_le_sum (s := univ) fun i _ => row i
  have h3 := lower_count K J sub
  have h4 := sum_le_sum (s := univ) fun i _ => (small i).1
  have h5 := sum_le_sum (s := univ) fun i _ => (show 3*d i + 1 ≤ D from (small i).2)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum] at h4 h5
  omega

end V6.Arms
