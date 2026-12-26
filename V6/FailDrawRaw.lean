import V6.FailDrawLocal
import V6.FailDrawBind

/-! Weighted transfer for all actual test incidences in a coloring. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}

variable [Fintype V] {θ H : Color V D → ℝ}

theorem stage_raw (ha : A = P.missing x) (hk : 2 ≤ A.card) (tn : ∀ C, 0 ≤ θ C)
    (hn : ∀ C, 0 ≤ H C) (hu : ∀ C, H C ≤ D) (cap : quota P x y e l R H) :
    rawBill A R (θ P) (stagePrice P x y e l) ≤
      tableSum P x A θ H + tableErr P x A θ := by
  unfold tableSum tableErr
  apply bind hk R (θ P) Aᶜ
    (fun d g t p i j => if TableLoss P x y p.1 p.2 t e g d
      (left A g d i) (right A g d i j) l ∧
      left A g d i ≠ right A g d i j then 1 else 0)
  · intro d t p i j
    rw [stagePrice,← ha]
    symm
    apply sum_subset (subset_univ _)
    intro g _ ng
    exact if_neg fun h => ng (mem_compl.mpr (ha ▸ h.1.1))
  exact fun d _ go _ hi _ hj => stage_local ha tn hn hu cap (mem_compl.mp go) d hi hj

theorem row_raw (ha : A = P.missing x) (hk : 2 ≤ A.card) (tn : ∀ C, 0 ≤ θ C)
    (R : Fin D → V → Finset (V × V)) :
    rawBill A R (θ P) (rowPrice P x) ≤ rowSum P x A θ + rowErr P x A θ := by
  let U := (univ : Finset (Fin D)) ×ˢ Aᶜ
  let F (d : Fin D) (k : Fin D × Fin D) (t : V) (p : V × V) (i j : Fin D) : ℝ :=
    if t ≠ x ∧ RowLoss P x p.1 p.2 t k.2 k.1 d (left A k.1 d i) (right A k.1 d i j) ∧
      left A k.1 d i ≠ right A k.1 d i j then 1 else 0
  let C (d : Fin D) (k : Fin D × Fin D) (i j : Fin D) : ℝ :=
    let u := left A k.1 d i
    let v := right A k.1 d i j
    let B := Dispatch.post P x k.1 d u v
    if u ≠ v then (if d ∈ A then 1 else 1+θ B) * ((Late.lost B x k.2 v u).card:ℝ) else 0
  let E (d : Fin D) (k : Fin D × Fin D) (i j : Fin D) : ℝ :=
    2*|θ P-θ (Dispatch.post P x k.1 d (left A k.1 d i) (right A k.1 d i j))|
  have eq (d t p i j) : rowPrice P x d t p i j = ∑ k ∈ U, F d k t p i j := by
    unfold U
    rw [rowPrice,← ha,sum_product]
    refine sum_congr rfl fun g _ => Eq.symm (sum_subset (subset_univ _) ?_)
    exact fun β _ no => if_neg fun h => no (mem_compl.mpr (ha ▸ h.2.1.1))
  have h := bind hk R (θ P) U F C E eq (fun d k m _ hi _ hj =>
    row_local ha tn R (mem_compl.mp (mem_product.mp m).2) d k.1 hi hj)
  simp only [U,sum_product] at h
  exact h

theorem unbounded_cost (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (tn : ∀ C, 0 ≤ θ C) (tu : θ P ≤ 1) (hn : ∀ C, 0 ≤ H C) (hu : ∀ C, H C ≤ D)
    (cap : quota P x y e l R H) (ok : ∀ d t, ∀ p ∈ R d t, Allowed P x y e l d t p) :
    (1-68/A.card)*FailWalk.testCount R ≤ signed P x A R (θ P) +
      tableSum P x A θ H + rowSum P x A θ + tableErr P x A θ + rowErr P x A θ :=
  (raw ha hk (tn P) tu ok).trans ((add_le_add
    (add_le_add le_rfl (stage_raw ha hk tn hn hu cap)) (row_raw ha hk tn R)).trans_eq (by ring))

end
end V6.FailDraw
