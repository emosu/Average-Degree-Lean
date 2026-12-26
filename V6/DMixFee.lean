import V6.DBase
import V6.EPBase

/-! Sizes of the image sets for the two orders of a mixed pair. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D}
    {x y v t : V} {i m c : Fin D} {j : ℕ}

def primary (P : Color V D) (x : V) (c : Fin D) (j : ℕ) (i : Fin D) : Finset V :=
  (EP.big (P.missing x).card j (N P x c)).filter fun t =>
    N P x c t = (P.missing x).card - 1 - j → P.record x i c ≠ some t

def secondary (P : Color V D) (x : V) (c : Fin D) (j : ℕ) (i : Fin D) : Finset V :=
  (EP.big (P.missing x).card j (N P x c)).filter fun t => P.record x i c ≠ some t

def residual (P : Color V D) (x : V) (c i : Fin D) : ℕ :=
  if P.record x i c = none then 1 else 0

private theorem enum {α : Type} (A : Finset α) (p : α → Prop) [DecidablePred p] :
    (A.filter p).card = ∑ a ∈ A, if p a then 1 else 0 := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]

theorem residual_eq (P : Color V D) (x : V) (c : Fin D) :
    (∑ i ∈ P.missing x, residual P x c i) + (∑ t, N P x c t) = (P.missing x).card := by
  unfold N
  simp_rw [enum]
  rw [sum_comm (s := (univ : Finset V)),← sum_add_distrib]
  have one (i : Fin D) : residual P x c i + (∑ t, if P.record x i c = some t then 1 else 0) = 1 := by
    cases h : P.record x i c with
    | none => simp [residual,h]
    | some t => simp [residual,h]
  simp_rw [one]
  simp

theorem N_sum_le (P : Color V D) (x : V) (c : Fin D) :
    (∑ t, N P x c t) ≤ (P.missing x).card := by
  have := residual_eq P x c
  omega

theorem sum_residual (P : Color V D) (x : V) (c : Fin D) :
    ∑ i ∈ P.missing x, residual P x c i = (P.missing x).card - (∑ t, N P x c t) :=
  Nat.eq_sub_of_add_eq (residual_eq P x c)

private theorem transpose {α β : Type} (A : Finset α) (B : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] :
    (∑ a ∈ A, (B.filter fun b => p a b).card) =
      ∑ b ∈ B, (A.filter fun a => p a b).card := by
  simp_rw [enum]
  exact sum_comm

omit [Fintype V] in
private theorem outside_count (P : Color V D) (x : V) (c : Fin D) (t : V) :
    ((P.missing x).filter fun i => P.record x i c ≠ some t).card =
      (P.missing x).card - N P x c t := by
  have eq := filter_card_add_filter_neg_card_eq_card (s := P.missing x) (fun i => P.record x i c = some t)
  exact Nat.eq_sub_of_add_eq (add_comm _ _ |>.trans eq)

theorem sum_secondary (P : Color V D) (x : V) (c : Fin D) (j : ℕ) :
    ∑ i ∈ P.missing x, (secondary P x c j i).card =
    ∑ t ∈ EP.big (P.missing x).card j (N P x c), ((P.missing x).card - N P x c t) := by
  unfold secondary
  rw [transpose _ _ (fun i t => P.record x i c ≠ some t)]
  exact sum_congr rfl fun t _ => outside_count P x c t

theorem sum_primary (P : Color V D) (x : V) (c : Fin D) (j : ℕ) :
    ∑ i ∈ P.missing x, (primary P x c j i).card ≤
    ∑ t ∈ EP.big (P.missing x).card j (N P x c),
      (if N P x c t = (P.missing x).card - 1 - j then j+1 else (P.missing x).card) := by
  unfold primary
  rw [transpose _ _ (fun i t => N P x c t = (P.missing x).card - 1 - j → P.record x i c ≠ some t)]
  apply sum_le_sum
  intro t _
  by_cases a : N P x c t = (P.missing x).card - 1 - j
  · rw [if_pos a]
    have sub : ((P.missing x).filter fun i =>
        N P x c t = (P.missing x).card - 1 - j → P.record x i c ≠ some t) ⊆
        ((P.missing x).filter fun i => P.record x i c ≠ some t) := by
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2 a⟩
    refine (card_le_card sub).trans ?_
    rw [outside_count,a]
    omega
  · rw [if_neg a]
    exact card_le_card (filter_subset _ _)

end
end V6.DCount
