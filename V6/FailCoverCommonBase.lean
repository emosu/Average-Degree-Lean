import V6.FanBounds
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity

/-! At most 21D pairs are lost at any of the first six rounds. The
bound includes diagonal pairs and both coordinates of the forbidden set. -/
namespace V6.FailCover
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {U : Type} {D n : ℕ} {A B : Finset (Fin D)} {E F : Finset U}
  {Accept : U → Fin D → Fin D → Prop} {ε : ℝ} {δ i : Fin n → Fin D}


def list (δ i : Fin n → Fin D) := univ.image δ ∪ univ.image i

theorem list_size (δ i : Fin n → Fin D) : (list δ i).card ≤ 2*n := by
  have count (a : Fin n → Fin D) : (univ.image a).card ≤ n := by
    simpa using (card_image_le (s := univ) (f := a))
  exact (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add (count δ) (count i))

structure Common (A : Finset (Fin D)) (Accept : U → Fin D → Fin D → Prop)
    (E : Finset U) (δ i : Fin n → Fin D) : Prop where
  inside : ∀ j, i j ∈ A
  left : Function.Injective δ
  right : Function.Injective i
  cross : ∀ j k, δ j ≠ i k
  accept : ∀ p ∈ E, ∀ j, Accept p (δ j) (i j)

def pairs (A : Finset (Fin D)) (Accept : U → Fin D → Fin D → Prop) (p : U) :=
  (univ ×ˢ A).filter fun r => Accept p r.1 r.2

def usable (A : Finset (Fin D)) (Accept : U → Fin D → Fin D → Prop)
    (B : Finset (Fin D)) (p : U) :=
  (pairs A Accept p).filter fun r => r.1 ∉ B ∧ r.2 ∉ B ∧ r.1 ≠ r.2

theorem pair_loss (p : U) (A : Finset (Fin D)) (Accept : U → Fin D → Fin D → Prop)
    (hb : B.card ≤ 10) :
    (pairs A Accept p).card ≤ (usable A Accept B p).card + 21*D := by
  let bad := (B ×ˢ A) ∪ ((univ : Finset (Fin D)) ×ˢ B) ∪ A.diag
  have small : A.card ≤ D := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have cost : bad.card ≤ 21*D := by
    unfold bad
    refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
    rw [card_product,card_product,diag_card,card_univ,Fintype.card_fin]
    have lt := Nat.mul_le_mul hb small
    have rt := Nat.mul_le_mul_left D hb
    omega
  have sub : pairs A Accept p ⊆ usable A Accept B p ∪ bad := by
    intro r m
    have a := (mem_product.mp (mem_filter.mp m).1).2
    by_cases hb₁ : r.1 ∈ B
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hb₁,a⟩)))
    by_cases hb₂ : r.2 ∈ B
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _
        (mem_product.mpr ⟨mem_univ _,hb₂⟩)))
    by_cases same : r.1 = r.2
    · exact mem_union_right _ (mem_union_right _ (mem_diag.mpr ⟨same.symm ▸ a,same⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨m,hb₁,hb₂,same⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left cost _))

theorem usable_dense (hk : 42 ≤ ε*A.card) (hb : B.card ≤ 10) (p : U)
    (dense : ε*D*A.card ≤ ((pairs A Accept p).card:ℝ)) :
    ε/2*D*A.card ≤ ((usable A Accept B p).card:ℝ) := by
  have q : ((pairs A Accept p).card:ℝ) ≤ (usable A Accept B p).card + 21*(D:ℝ) := by
    exact_mod_cast pair_loss p A Accept hb
  have m := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) D)
  linarith only [dense,q,m]

def support (E : Finset U) (A : Finset (Fin D)) (Accept : U → Fin D → Fin D → Prop)
    (B : Finset (Fin D)) (r : Fin D × Fin D) := E.filter fun p => r ∈ usable A Accept B p

theorem count_pairs (E : Finset U) (A : Finset (Fin D))
    (Accept : U → Fin D → Fin D → Prop) (B : Finset (Fin D)) :
    (∑ p ∈ E, (usable A Accept B p).card) =
      ∑ r ∈ univ ×ˢ A, (support E A Accept B r).card := by
  unfold support
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter,filter_mem_eq_inter]
  have sub : usable A Accept B p ⊆ univ ×ˢ A :=
    (filter_subset _ _).trans (filter_subset _ _)
  rw [inter_eq_right.mpr sub]

end
end V6.FailCover
