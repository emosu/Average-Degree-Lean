import V6.FailLargeMean
import V6.FailLargeTest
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
set_option maxHeartbeats 2800000
variable {β u ε : ℝ} {L : V → ℝ} {marks : Bool}
open Batch
namespace Large
variable (B : Large G P x y e A n marks) {K : ℝ}


theorem rough_coverage (crit : G.Critical D) (frame : Frame G P x y) (hd : 64 ≤ D)
    (hn : 0 ≤ α) (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ reference G D t)
    (lb : ∀ t, L t ≤ α*D) :
    (1-Batch.factor D 0)*B.massRate L ≤ B.cost (fun Q => (B.q Q).charged) +
      2*α*B.meanZ + coverFee D 0 := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have raw := mean_coverage crit frame hd B.q lp cap
    (k:=3) (by simp)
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
    ring
  unfold massRate cost Batch.factor coverFee
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (D:ℝ)^3)]
  refine (raw.trans (add_le_add (add_le_add le_rfl pk) le_rfl)).trans_eq ?_
  field_simp
  ring


theorem absorption (crit : G.Critical D) (frame : Frame G P x y) (hd : 64 ≤ D)
    (hk : 136 ≤ A.card) (hl : 8 ≤ l)
    (drop : mean (fun Q : Space P x y => countZ Q.val x y e A n) ≤
      mean (fun Q : Space P x y => countZ Q.val x y e A (n+1)) + 2*D/l)
    (h₁ : Batch.factor D 0 ≤ 1/4) (h₂ : coverFee D 0 ≤ 1)
    (h₃ : FailOmit.rate 3 200 D ≤ 1) :
    B.massRate (reference G D) ≤ 100 ∧ B.walkRate (reference G D) ≤ 200 := by
  have ub (t : V) : reference G D t ≤ 1*(D:ℝ) := by
    rw [one_mul]
    exact (ref_le G D t).trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  have a := B.rough_coverage crit frame hd zero_le_one (reference_pos G D) (fun _ => le_rfl) ub
  have b := B.rough_walk crit frame hd (by omega)
  have c := B.rough crit frame hd hk hl drop (F:=fun Q => (B.q Q).charged)
    (fun Q => (B.q Q).unbounded_allowed) (fun Q => (B.q Q).within)
  have mc : B.massRate (reference G D) ≤ 100 := by
    linarith only [a,c,h₂,mul_le_mul_of_nonneg_right h₁ B.ref_mass_nn,(B.controls crit).2.1]
  refine ⟨mc,?_⟩
  set Y := B.walkRate (reference G D)
  by_contra! over
  have lin : Y*FailOmit.rate 3 200 D - 200*FailOmit.rate 3 Y D =
      (Y-200)*FailOmit.rate 3 0 D := by unfold FailOmit.rate; ring
  have nn : 0 ≤ FailOmit.rate 3 0 D := by
    unfold FailOmit.rate
    rw [zero_div,zero_add]
    positivity
  have hit := mul_nonneg (sub_nonneg.mpr over.le) nn
  linarith only [lin,hit,mc,b,over,mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ Y)]

end Large

end
end V6.FailWalk