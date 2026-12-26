import V6.JointPaletteSmall
import V6.JointDropLog

/-! At large terminals a bounded number of omitted labels can be
paid by a small multiple of the truncated deficiency. -/
namespace V6.Joint
open Color Graph Graph.Chain Real Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] {D l : ℕ} {G : Graph V} {P : Color V D} {x y u v w t : V}
  {I K : Finset (Fin D)} {g e : Fin D} {fixed : Bool} {X : Finset V}


def largeEnds (G : Graph V) (D : ℕ) (x v : V) :=
  ((G.N v).erase x).filter fun t => ¬ (G.p D t:ℝ) ≤ (log D)^2

def Plan.large (G : Graph V) (p : Plan P x y e fixed I l X) :=
  ∑ v ∈ X, ∑ t ∈ largeEnds G D x v, p.atEnd v t

theorem Plan.split (G : Graph V) (p : Plan P x y e fixed I l X) :
    labelBill G p = p.small G + p.large G := by
  unfold labelBill Plan.small Plan.large
  rw [← sum_add_distrib]
  exact sum_congr rfl fun v _ => (sum_filter_add_sum_filter_not
    ((G.N v).erase x) (fun t => (G.p D t:ℝ) ≤ (log D)^2) (p.atEnd v)).symm

theorem Plan.large_point (G : Graph V) (hd : 2 ≤ D)
    (p : Plan P x y e fixed I l (primed G P x y e fixed I l)) :
    p.large G ≤ (((dropColors P x e fixed).card:ℝ)+paletteSize fixed I l) /
        (log D)^2 * Yraw G P x y e fixed I l := by
  have hp : (1:ℝ) < D := by exact_mod_cast hd
  have hl : 0 < log D := log_pos hp
  let B := ((dropColors P x e fixed).card:ℝ)+paletteSize fixed I l
  have bn : 0 ≤ B := by unfold B; positivity
  unfold Plan.large Yraw
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset
    (fun t => ¬ (G.p D t:ℝ) ≤ (log D)^2) ((G.N v).erase x))
    (fun t _ _ => mul_nonneg (by positivity) (L₀_nonneg _ _ _)))
  refine sum_le_sum fun t ht => (p.end_size hv t).trans ?_
  have low : (log D)^2 ≤ L₀ G D t :=
    le_min (lt_of_not_ge (mem_filter.mp ht).2).le (log_sq_cap hd)
  calc
    B = B / (log D)^2 * (log D)^2 := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

end
end V6.Joint
