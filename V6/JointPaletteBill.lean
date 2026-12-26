import V6.JointPaletteMean
import V6.JointPaletteLarge

/-! Full expected label bill. This includes every unconditional
omission and the label of xv for all nonregular edges from v. -/
namespace V6.Joint
open Color Graph Graph.Chain Real Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] {D l : ℕ} {G : Graph V} {P : Color V D} {x y u v w t : V}
  {I K : Finset (Fin D)} {g e : Fin D} {fixed : Bool} {X : Finset V}


theorem labelBill_mean (f : Frame G P x y) (hd : 2 ≤ D)
    (plans : ∀ Q : Space P x y, Plan Q.val x y e fixed I l (primed G Q.val x y e fixed I l)) :
    mean (fun Q => labelBill G (plans Q)) ≤
      (G.deg x:ℝ) * (((dropColors P x e fixed).card:ℝ)+1+
        (paletteSize fixed I l:ℝ)*(1+paletteSize fixed I l)) * (99*(log D)^2+1) +
      (((dropColors P x e fixed).card:ℝ)+paletteSize fixed I l)/(log D)^2 *
        mean (fun Q : Space P x y => Yraw G Q.val x y e fixed I l) := by
  have b := mean_linear_bound (fun Q => labelBill G (plans Q))
    (fun Q => (plans Q).small G) (fun Q : Space P x y => Yraw G Q.val x y e fixed I l)
    ((((dropColors P x e fixed).card:ℝ)+paletteSize fixed I l)/(log D)^2) 0
    (fun Q => by
      dsimp only
      rw [add_zero,Plan.split,← Plan.drop_eq Q]
      exact add_le_add le_rfl (Plan.large_point G hd (plans Q)))
  rw [add_zero] at b
  exact b.trans (add_le_add (plan_small_mean f hd plans) le_rfl)

end
end V6.Joint
