import V6.LBasic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a b c i j : Fin D} {Q : Space P x y} {r : Tag V D} {o : Obs P x y}


def free (Q : Space P x y) (t : V) (c : Fin D) :=
  (P.missing x ∩ Q.val.missing t) \ endpoints Q t c

def choices (t : V) (o : Obs P x y) :=
  (P.missing x ∩ o.1.val.missing t) \ {o.2.a,o.2.b}

def trials (t : V) (U : Finset (Obs P x y)) :=
  (U ×ˢ (univ : Finset (Fin D))).filter fun p => p.2 ∈ choices t p.1

def hits (t : V) (U : Finset (Obs P x y)) :=
  (trials t U).filter fun p => ¬ p.1.1.val.link p.2 p.1.2.c x t

def rejected (t : V) (U : Finset (Obs P x y)) :=
  (trials t U).filter fun p => p.1.1.val.link p.2 p.1.2.c x t

theorem mem_trial {U : Finset (Obs P x y)} {p : Obs P x y × Fin D} :
    p ∈ trials t U ↔ p.1 ∈ U ∧ p.2 ∈ P.missing x ∧ p.1.1.val.miss t p.2 ∧
      p.2 ≠ p.1.2.a ∧ p.2 ≠ p.1.2.b := by
  simp [trials,choices,mem_missing,and_assoc]

omit [Fintype V] in
theorem eraseTwo (A : Finset (Fin D)) (i j : Fin D) :
    A.card ≤ (A \ {i,j}).card + 2 := by
  have m := card_sdiff_add_card_inter A ({i,j} : Finset (Fin D))
  have n := (card_le_card (show A ∩ ({i,j} : Finset (Fin D)) ⊆ {i,j} from inter_subset_right)).trans
    ((card_insert_le _ _).trans (show ({j} : Finset (Fin D)).card + 1 ≤ 2 by simp))
  omega

variable {U R : Finset (Obs P x y)}

theorem lowerTrials (h : AtT G P x y e t)
    (hu : ∀ o ∈ U, Line o.1 t o.2 ∧ o.2.c ∉ pal P x e) :
    (D - G.deg x - G.deg t) * U.card ≤ (trials t U).card := by
  have bound (o) (ho : o ∈ U) :
      D - G.deg x - G.deg t ≤ (choices t o).card := by
    obtain ⟨l,hc⟩ := hu o ho
    have more := h.more o.1 (fun m => hc (mem_insert_of_mem m)) ⟨o.2.w,o.1.val.symm l.wt⟩
    exact Nat.le_of_add_le_add_right (more.trans (eraseTwo _ _ _))
  rw [Nat.mul_comm,← smul_eq_mul,← sum_const]
  refine (sum_le_sum bound).trans ?_
  rw [trials,card_filter, sum_product]
  simp only [← card_filter,filter_mem_eq_inter,univ_inter]
  exact le_rfl

theorem lowerHits {n : ℕ} (t : V) (U : Finset (Obs P x y))
    (hu : ∀ o ∈ U, n + 2 ≤ (free o.1 t o.2.c).card) :
    n * U.card ≤ (hits t U).card := by
  have aux (o : Obs P x y) (ho : o ∈ U) :
      n ≤ ((free o.1 t o.2.c) \ {o.2.a,o.2.b}).card :=
    Nat.le_of_add_le_add_right ((hu o ho).trans (eraseTwo _ _ _))
  rw [Nat.mul_comm,← smul_eq_mul,← sum_const]
  refine (sum_le_sum aux).trans ?_
  rw [hits,trials,filter_filter,card_filter,sum_product]
  apply sum_le_sum
  intro o _
  rw [← card_filter]
  apply card_le_card
  intro i hi
  obtain ⟨he,neq⟩ := mem_sdiff.mp hi
  obtain ⟨inside,no⟩ := mem_sdiff.mp he
  refine mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨inside,neq⟩,?_⟩
  exact fun v => no (mem_filter.mpr ⟨(mem_inter.mp inside).1,
    mem_missing.mp (mem_inter.mp inside).2,v⟩)

theorem rejected_bound (h : AtT G P x y e t)
    (hu : ∀ o ∈ U, Line o.1 t o.2 ∧ o.2.c ∉ pal P x e) :
    (rejected t U).card ≤ (Cset P x y e t).card * (D - G.deg x + 1) := by
  rw [← h.in_card,← card_product]
  let map := fun p : Obs P x y × Fin D => ((p.1.1,p.1.2.c,p.2),p.1.2.a)
  apply card_le_card_of_injOn map
  · intro p hp
    obtain ⟨m,l⟩ := mem_filter.mp hp
    obtain ⟨i,ii,mi,_⟩ := mem_trial.mp m
    obtain ⟨v,hc⟩ := hu _ i
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc,mem_filter.mpr ⟨ii,mi,l⟩⟩,v.inside⟩
  · rintro ⟨⟨Q,r⟩,i⟩ m ⟨⟨Q',r'⟩,i'⟩ m' eq
    simp only [map, Prod.mk.injEq] at eq
    obtain ⟨⟨rfl,hc,rfl⟩,ha⟩ := eq
    have l := (hu _ (mem_trial.mp (mem_filter.mp m).1).1).1
    have l' := (hu _ (mem_trial.mp (mem_filter.mp m').1).1).1
    change Line Q t r at l
    change Line Q t r' at l'
    have hz := l.yz
    have hw := l.wt
    rw [ha] at hz
    rw [hc] at hw
    rw [l.ext l' (Q.val.det hz l'.yz) (Q.val.det (Q.val.symm hw) (Q.val.symm l'.wt))]


end
end V6.LCount
