import V6.JointCostBase
import V6.JointNonLocal
import V6.JointDropLog
import V6.JointAbsences
import V6.JointEta
import V6.JointEtaFixed
import V6.JointPaletteBill

/-! Expected contributions of the exceptional terms in the destination
bounds. The choice of plan may depend on the entire coloring. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t v u : V} {d h e : Fin D} {E : Finset (V × V)}
variable {fixed : Bool} {I : Finset (Fin D)} {l : ℕ}

def costError (G : Graph V) (p : Plan P x y e fixed I l (primed G P x y e fixed I l)) : ℝ :=
  dropWeight G P x y e fixed I l + nonCost G P x y e fixed I l + labelBill G p

private theorem mean_pair {Ω : Type} [Fintype Ω] (A B : Ω → ℝ) :
    mean (fun q => A q + B q) = mean A + mean B := by
  unfold mean
  rw [sum_add_distrib,add_div]

theorem firstError_mean (h : G.Critical D) (f : Frame G P x y) (hd : 2 ≤ D)
    (he : P.miss y e) (isub : fixed = true → I ⊆ P.missing x)
    (good : fixed = true → (∑ v ∈ G.N y, (G.p D v:ℝ)) ≤ (D:ℝ)*Real.log D)
    (hk : fixed = true → 2 ≤ (P.missing x).card) (l : ℕ) :
    mean (fun Q : Space P x y => firstError G Q.val x y e fixed I l) ≤
      firstAllowance D (G.deg x) (P.missing x).card fixed := by
  cases fixed
  · exact eta_mean h f he l
  simp only [firstError,if_true]
  rw [mean_pair (fun Q : Space P x y => fixedOmissions G Q.val x y e I l)
    (fun Q => ((nonAbs G Q.val x y e I l).card:ℝ))]
  exact add_le_add (fixed_omissions_mean f he hd I l)
    (nonAbs_mean h f hd (hk rfl) (isub rfl) (good rfl) e l)

theorem nonCost_mean (h : G.Critical D) (f : Frame G P x y) (hd : 2 ≤ D)
    (isub : fixed = true → I ⊆ P.missing x)
    (good : fixed = true → (∑ v ∈ G.N y, (G.p D v:ℝ)) ≤ (D:ℝ)*Real.log D)
    (e : Fin D) (l : ℕ) :
    mean (fun Q : Space P x y => nonCost G Q.val x y e fixed I l) ≤
      if fixed then (D:ℝ)*Real.log D * (((P.missing x).card:ℝ)*
        (Real.log D + 13*Real.sqrt D)) else 0 := by
  cases fixed
  · simp [nonCost,mean]
  exact nonEdges_mean h f hd (isub rfl) (good rfl) e l (L₀ G D) (L₀_nonneg G D)
    (fun t => min_le_left _ _)

omit [Fintype V] in
theorem drop_card (f : Frame G P x y) (he : P.miss y e) (fixed : Bool) :
    ((dropColors P x e fixed).card:ℝ) = dropped (P.missing x).card fixed := by
  have ne : e ∉ P.missing x :=
    fun m => f.B.block.disj f.B.ne f.B.empty (mem_missing.mp m) he
  cases fixed <;> simp [dropColors,dropped,card_insert_of_not_mem ne]

theorem sparse_mean (f : Frame G P x y) (hd : 2 ≤ D) (he : P.miss y e) (fixed : Bool) :
    mean (fun Q : Space P x y => sparseEdgeError G Q.val x y e fixed) ≤
      dropped (P.missing x).card fixed *
        ((G.deg x:ℝ)*D/Real.log D + if fixed then 4*(D:ℝ) else (G.deg x:ℝ)) := by
  cases fixed
  · simpa [dropped] using sparse_mean_unbounded f hd he
  rw [← drop_card f he]
  exact sparse_mean_fixed f hd e

theorem dropWeight_mean (f : Frame G P x y) (hd : 2 ≤ D) (he : P.miss y e)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) :
    mean (fun Q : Space P x y => dropWeight G Q.val x y e fixed I l) ≤
      dropped (P.missing x).card fixed * (Real.log D)^2 * G.deg x +
      dropped (P.missing x).card fixed *
        ((G.deg x:ℝ)*D/Real.log D + if fixed then 4*(D:ℝ) else (G.deg x:ℝ)) +
      dropped (P.missing x).card fixed / Real.log D *
        mean (fun Q : Space P x y => Yraw G Q.val x y e fixed I l) := by
  have pre := mean_linear_bound (fun Q : Space P x y => dropWeight G Q.val x y e fixed I l)
    (fun Q => sparseEdgeError G Q.val x y e fixed)
    (fun Q => Yraw G Q.val x y e fixed I l)
    (dropped (P.missing x).card fixed / Real.log D)
    (dropped (P.missing x).card fixed * (Real.log D)^2 * G.deg x)
    (fun Q => by
      have one := drop_bound (LowSquare.sample f Q) hd (log_sq_cap hd) e fixed I l
      rw [Plan.drop_eq,drop_card f he] at one
      exact one.trans_eq (by ac_rfl))
  refine pre.trans ?_
  rw [add_comm (_ + _),← add_assoc]
  exact add_le_add (add_le_add le_rfl (sparse_mean f hd he fixed)) le_rfl

theorem costError_mean (h : G.Critical D) (f : Frame G P x y) (hd : 2 ≤ D)
    (he : P.miss y e) (isub : fixed = true → I ⊆ P.missing x)
    (good : fixed = true → (∑ v ∈ G.N y, (G.p D v:ℝ)) ≤ (D:ℝ)*Real.log D)
    (plans : ∀ Q : Space P x y, Plan Q.val x y e fixed I l (primed G Q.val x y e fixed I l)) :
    mean (fun Q => costError G (plans Q)) ≤
      edgeAllowance D (G.deg x) (P.missing x).card (paletteSize fixed I l) fixed +
      edgeRate D (P.missing x).card (paletteSize fixed I l) fixed *
        mean (fun Q : Space P x y => Yraw G Q.val x y e fixed I l) := by
  let A (Q : Space P x y) := dropWeight G Q.val x y e fixed I l
  let B (Q : Space P x y) := nonCost G Q.val x y e fixed I l
  let C (Q : Space P x y) := labelBill G (plans Q)
  have bill := labelBill_mean f hd plans
  rw [drop_card f he] at bill
  change mean (fun Q => A Q + B Q + C Q) ≤ _
  rw [mean_pair (fun Q => A Q + B Q) C,mean_pair A B]
  refine (add_le_add (add_le_add (dropWeight_mean f hd he fixed I l)
    (nonCost_mean h f hd isub good e l)) bill).trans_eq ?_
  unfold edgeAllowance edgeRate
  dsimp only
  rw [add_mul (_ / Real.log D) (_ / (Real.log D)^2)]
  ac_rfl

end
end V6.Joint
