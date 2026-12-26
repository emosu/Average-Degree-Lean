import V6.FailBatchCombine
import V6.FailFixedLimits
import V6.JointUniform
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]
variable {G : Graph V} {S : Finset V} {R : Fin D → V → Finset (V × V)}
open DCount Persist
variable {e : Fin D} {l n : ℕ}
  {F : Space P x y → Fin D → V → Finset (V × V)}
  {wit : Space P x y → V → Finset (Fin D)}
  {α : ℝ}
open Graph Graph.Chain FailCover FailOmit
set_option maxHeartbeats 2400000
open Batch Filter
set_option maxHeartbeats 3000000

def dropAt (P : Color V D) (x y : V) (e : Fin D) (I : Finset (Fin D)) (l n : ℕ) :=
  mean (fun q : Space P x y => prev q.val x y e (P.missing x) I n) ≤
  mean (fun q : Space P x y => prev q.val x y e (P.missing x) I (n+1)) + 2*D/l

def FixedBound (D k : ℕ) (ε : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] {G : Graph V} {P : Color V D} {x y : V} {e : Fin D}
    {I : Finset (Fin D)}, G.Critical D → Frame G P x y → P.miss y e →
    let A := P.missing x
    let l := ⌊Real.log D⌋₊
    A.card = k → I ⊆ A → (A \ I).card = 3 → 11 ≤ I.card →
    Joint.Tp G D y ≤ Real.log D →
    0 < l ∧ (∃ n : ℕ, l/2 ≤ n ∧ n < l ∧ dropAt P x y e I l n) ∧
    ∀ n : ℕ, dropAt P x y e I l n →
      ∀ (α : ℝ) (L : V → ℝ) (p : ℕ → ℝ), 0 ≤ α → α ≤ 1/2 →
      (∀ t, 0 ≤ L t) → (∀ t, L t ≤ reference G D t) → (∀ t, L t ≤ α*D) →
      (∀ u, p u ≤ u) →
      walkPay G P x y e A I n L p ≤ envelope α (param I) (qRate P x y e A I n) + ε

/-- Fixed deficiency, for each reserve separately. The conclusion holds at any
level meeting the expected-drop test. The test is attained in the upper half. -/
theorem fixed_eventually (k : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, FixedBound D k ε := by
  filter_upwards [cutoff_eventually,(factor_zero k).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    (cover_zero k).eventually (gt_mem_nhds zero_lt_one),
    (rest_zero k).eventually (gt_mem_nhds zero_lt_one),
    (error_zero k).eventually (gt_mem_nhds ep)] with D hc a b c small
  intro V inst G P x y e I crit frame he A l eq sub res hm good
  obtain ⟨hd,hr,low⟩ := hc
  have hl : 0 < l := Nat.cast_pos.mp hr
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have gg : (∑ v ∈ P.allNbr x y y, ((D - P.deg x y v : ℕ) : ℝ)) ≤ (D:ℝ)*Real.log D := by
    simp only [frame.deg]
    rw [mul_comm]
    refine le_trans ?_ ((div_le_iff₀ dp).mp good)
    have part : P.allNbr x y y ⊆ G.N y :=
      fun _ h => mem_N.mpr ((frame.E _ _).mp (mem_filter.mp h).2.1)
    exact sum_le_sum_of_subset_of_nonneg part (fun _ _ _ => Nat.cast_nonneg _)
  refine ⟨hl,choose_level P x y e true A I hl,?_⟩
  intro n drop α L p hn hu lp cap lb hp
  obtain ⟨B⟩ := Batch.make frame he sub hm n
  change (P.missing x).card = k at eq
  subst k
  exact (B.combine crit frame hd hr low sub res hm gg hl drop
    (le_of_lt a) (le_of_lt b) (le_of_lt c) hn hu lp cap lb p hp).trans
    (add_le_add_left (le_of_lt small) _)

end
end V6.FailWalk