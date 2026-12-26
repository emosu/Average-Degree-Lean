import V6.FailBatchAbsorb
import V6.FailCover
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
namespace Batch
variable (B : Batch G P x y e A I n) {L : V → ℝ} {K : ℝ}

theorem mass_cover (crit : G.Critical D) (frame : Frame G P x y) (hd : 64 ≤ D)
    (hn : 0 ≤ α) (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ reference G D t)
    (lb : ∀ t, L t ≤ α*D) :
    (1-factor D A.card)*B.massRate L ≤ B.costs + 2*α*B.meanZ + coverFee D A.card := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have raw := mean_coverage crit frame hd B.q lp cap
    (k:=3+A.card) (by simp only [if_true,B.ha,le_refl])
  have pk : mean (fun Q => (B.q Q).pickedCost L) ≤ 2*α*(D:ℝ)^3*B.meanZ := by
    have a := div_le_div_of_nonneg_right
      (sum_le_sum (s:=univ) fun Q _ => (B.q Q).picked_bound crit hn lb)
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Space P x y)))
    unfold meanZ mean SZ
    rw [← mul_sum] at a
    rw [← sum_div]
    refine a.trans_eq ?_
    rw [div_right_comm _ (D:ℝ)]
    field_simp
    <;> ring
  unfold massRate costs factor coverFee
  rw [mean_div,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (D:ℝ)^3)]
  refine (raw.trans (add_le_add (add_le_add le_rfl pk) le_rfl)).trans_eq ?_
  field_simp
  <;> ring

theorem uniform_bound (crit : G.Critical D) (frame : Frame G P x y) (hd : 64 ≤ D)
    (hr : 0 < cutoff D) (small : 2*cutoff D*((D:ℝ)^(2/3:ℝ)+2) ≤ D)
    (sub : I ⊆ A) (res : (A \ I).card = 3) (hm : 11 ≤ I.card)
    (good : (∑ v ∈ P.allNbr x y y, ((D - P.deg x y v : ℕ) : ℝ)) ≤ (D:ℝ)*Real.log D)
    (hl : 0 < l) (drop : mean (fun q : Space P x y => prev q.val x y e A I n) ≤
      mean (fun q : Space P x y => prev q.val x y e A I (n+1)) + 2*D/l)
    (h₁ : factor D A.card ≤ 1/4) (h₂ : coverFee D A.card ≤ 1)
    (h₃ : remainder D A.card 52 ≤ 1) :
    B.massRate (reference G D) ≤ 24 ∧ B.walkRate (reference G D) ≤ 52 := by
  have ub (t : V) : reference G D t ≤ 1*(D:ℝ) := by
    rw [one_mul]
    exact (ref_le G D t).trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  have a := B.mass_cover crit frame hd zero_le_one (reference_pos G D) (fun _ => le_rfl) ub
  have b := B.walk_mean crit frame hd hr small res hm good zero_le_one
    (reference_pos G D) (fun _ => le_rfl) ub le_rfl
  refine absorption hd hr h₁ h₂ h₃ B.ref_mass_nn (a.trans ?_) (b.trans ?_)
  · have u := B.mass_bound crit frame hm hl sub drop
    linarith only [u,(B.controls crit).2.1]
  · rw [show coeff true 1 = 1/4 by norm_num [coeff]]
    linarith only [(B.controls crit).2.1]

end Batch

end
end V6.FailWalk