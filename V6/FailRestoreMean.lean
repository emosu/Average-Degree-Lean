import V6.FailRestore
import V6.DSpend
namespace V6.Restore
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]
variable {G : Graph V} {S : Finset V} {R : Fin D → V → Finset (V × V)}
variable {ν β c i : Fin D} {B : Finset (Fin D)} {w : V}

def blockedWalks (P : Color V D) (x : V) (β i : Fin D) (p : ℕ) :=
  (univ : Finset (V × V × V)).filter fun q =>
    p ≤ (P.missing q.1).card ∧ bad P x q.1 β i ∧ P.edge q.1 q.2.1 β ∧ P.edge q.2.1 q.2.2 i

def height (P : Color V D) (x : V) (β i : Fin D) (p : ℕ) :=
  ((blockedWalks P x β i p).card:ℝ)

theorem sum_height (P : Color V D) (x : V) (β : Fin D) (p : ℕ) :
    (∑ i ∈ P.missing x, height P x β i p) ≤ ((pairs P x β p).card:ℝ) := by
  unfold height
  rw [← Nat.cast_sum,← card_sigma]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun u => ⟨u.2.1,u.1⟩) ?_ ?_
  · intro a ha
    obtain ⟨low,h,_⟩ := (mem_filter.mp (mem_sigma.mp ha).2).2
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,low,_,h⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  · rintro ⟨i,t,w,u⟩ h ⟨j,v,y,z⟩ h' eq
    dsimp only at eq
    cases eq
    obtain ⟨e,g⟩ := (mem_filter.mp (mem_sigma.mp h).2).2.2.2
    obtain ⟨e',g'⟩ := (mem_filter.mp (mem_sigma.mp h').2).2.2.2
    have ww : w = y := P.det e e'
    subst y
    have uu : u = z := P.det g g'
    subst z
    rfl

theorem uniform_height (hb : β ∉ P.missing x) (kh : 200 ≤ (P.missing x).card)
    {ε : ℝ} (ep : 0 < ε) (big : 200 ≤ ε*D)
    (u : Fin D → Equiv.Perm (Space P x y)) :
    mean (fun q : Space P x y => ∑ i ∈ P.missing x,
       height (u i q).val x β i ⌈ε*D⌉₊) / (P.missing x).card ≤
      800/ε/(P.missing x).card := by
  have permute : mean (fun q : Space P x y => ∑ i ∈ P.missing x,
       height (u i q).val x β i ⌈ε*D⌉₊) =
      mean (fun q : Space P x y => ∑ i ∈ P.missing x, height q.val x β i ⌈ε*D⌉₊) := by
    unfold mean
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    congr 1
    exact sum_congr rfl fun i _ => Equiv.sum_comp (u i) (fun q => height q.val x β i ⌈ε*D⌉₊)
  rw [permute]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine mean_le_const fun q => ?_
  rw [← DCount.space_A q]
  refine (sum_height q.val x β _).trans ?_
  have dp : 0 < (D:ℝ) := by
    by_contra! hh
    linarith only [big,mul_nonpos_of_nonneg_of_nonpos ep.le hh]
  have cp := Nat.le_ceil (ε*D)
  have large := exceptional_large (β:=β) (P:=q.val) (x:=x)
    (by rwa [DCount.space_A]) ⌈ε*D⌉₊ (by exact_mod_cast big.trans cp) (by rwa [DCount.space_A])
  rw [le_div_iff₀ ep]
  apply le_of_mul_le_mul_right _ dp
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left cp (Nat.cast_nonneg _)).trans (by exact_mod_cast large)

end
end V6.Restore