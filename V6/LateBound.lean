import V6.LatePoint
namespace V6.DCount.Late
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {k : ℕ}

open Dispatch Loss
set_option maxHeartbeats 900000

theorem cost_congr {A O : Finset (Fin D)} {L T : Charge D}
    (hh : ∀ g d i j, i ∈ A → j ∈ A → L g d i j = T g d i j) :
    fullCost A O L = fullCost A O T := by
  unfold fullCost
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
  · exact sum_congr rfl fun g hg => sum_congr rfl fun d hd =>
      hh _ _ _ _ hg (mem_erase.mp hd).2
  · refine sum_congr rfl fun c _ => sum_congr rfl fun i hi => ?_
    exact congrArg₂ (·+·)
      (congrArg (· / ((A.card:ℝ)-1)) (sum_congr rfl fun j hj =>
        hh i c i j hi (mem_erase.mp hj).2))
      (congrArg (· / ((A.card:ℝ)-1)) (sum_congr rfl fun j hj =>
        hh c i i j hi (mem_erase.mp hj).2))
  · exact sum_congr rfl fun g _ => sum_congr rfl fun d _ =>
      congrArg (· / ((A.card:ℝ)*(A.card-1))) (sum_congr rfl fun i hi =>
        sum_congr rfl fun j hj => hh _ _ _ _ hi (mem_erase.mp hj).2)

theorem undo (h : P.Blank x y) (e : Fin D) :
    (∑ Q : Space P x y, fullCost (P.missing x) (P.outside x e) (openCost Q.val x e)) =
    ∑ Q : Space P x y, fullCost (P.missing x) (P.outside x e) (cost Q.val x (P.outside x e)) := by
  rw [sum_fullCost, sum_fullCost]
  refine cost_congr ?_
  intro g d i j hi hj
  have r := sum_post h hi hj g d (fun Q => cost Q x (P.outside x e) g d i j)
  refine Eq.trans (sum_congr rfl ?_) r
  intro Q _
  simp only [openCost,space_O,cost]

theorem post_bound (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hk : 2 ≤ (P.missing x).card) (hD : 36 ≤ D) :
    mean (fun Q : Space P x y => fullCost (P.missing x) (P.outside x e) (openCost Q.val x e)) ≤
    ((D:ℝ)-2)*((D:ℝ)-3)*mean (fun Q : Space P x y =>
      ((P.outside x e).card:ℝ)-D*Saving.B Q.val x e (P.missing x).card) := by
  obtain ⟨ha,hd,ho⟩ := base_sizes h f he
  have size : (P.missing x).card + (P.outside x e).card + 1 = D := by omega
  have dis : Disjoint (P.outside x e) (P.missing x) :=
    disjoint_left.mpr fun c hc h' => (mem_filter.mp hc).2.1 (mem_missing.mp h')
  have pos : 0 ≤ ((D:ℝ)-2)*((D:ℝ)-3) := by
    have hd' : (36:ℝ) ≤ D := by exact_mod_cast hD
    exact mul_nonneg (by linarith) (by linarith)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (outside_loss f.B hk e (by omega)) pos)
  unfold mean
  rw [undo f.B, ← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun Q _ => point Q.val x size hk dis


end
end V6.DCount.Late
