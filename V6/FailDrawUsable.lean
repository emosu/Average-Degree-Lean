import V6.FailUsable
import V6.FailRestoreMean
import V6.FailCostChange

/-! Counting successful draws that can be used after protecting the outside row. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}
variable [Fintype V] {wit : V → Finset (Fin D)}


def usablePrice (P : Color V D) (x y : V) (e : Fin D) (l : ℕ) (W : V → Finset (Fin D))
    (d : Fin D) (t : V) (p : V × V) (i j : Fin D) : ℝ :=
  if ∃ a β g, P.edge y p.1 a ∧ Usable P x y p.1 p.2 t a e β g d
      (left (P.missing x) g d i) (right (P.missing x) g d i j) (W p.1) l then 1 else 0

def usableCount (P : Color V D) (x y : V) (e : Fin D) (l : ℕ) (W : V → Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) : ℝ :=
  ∑ d, ∑ t, ∑ p ∈ R d t, avg (P.missing x) (usablePrice P x y e l W d t p)



def heightTip (P : Color V D) (x : V) (A : Finset (Fin D)) (m : ℕ) (β g d i j : Fin D) :=
  let u := left A g d i
  let v := right A g d i j
  if u ≠ v then Restore.height (imageRow P x β g d u v) x β u m else 0

def heightCost (P : Color V D) (x : V) (A : Finset (Fin D)) (m : ℕ) :=
  ∑ β ∈ Aᶜ, ∑ d, ∑ g, avg A (heightTip P x A m β g d)

theorem mean_image (blank : P.Blank x y) (ha : A = P.missing x)
    (hi : i ∈ A) (hj : j ∈ A) (β g d : Fin D) (f : Color V D → ℝ) :
    mean (fun Q : Space P x y => f (imageRow Q.val x β g d i j)) =
      mean (fun Q : Space P x y => f Q.val) := by
  refine (mean_post blank ha hi hj g d
    (fun C => f ((C.sweep x j β).sweep x i β))).trans ?_
  unfold mean
  refine congrArg (· / (Fintype.card (Space P x y):ℝ)) ?_
  exact (Equiv.sum_comp (perm blank (i:=j) (mem_missing.mp (ha ▸ hj)) β)
    (fun Q => f (Q.val.sweep x i β))).trans
      (Equiv.sum_comp (perm blank (i:=i) (mem_missing.mp (ha ▸ hi)) β) (fun Q => f Q.val))

def meanHeight (P : Color V D) (x y : V) (β : Fin D) (m : ℕ) (_s : Bool) (i _j : Fin D) :=
  mean (fun Q : Space P x y => Restore.height Q.val x β i m)

theorem mean_tip (blank : P.Blank x y) (ha : A = P.missing x)
    (m : ℕ) (β g d : Fin D) :
    mean (fun Q : Space P x y => avg A (heightTip Q.val x A m β g d)) =
      byLabel A (meanHeight P x y β m) g d := by
  rw [mean_avg]
  apply avg_eq
  intro i hi j hj
  by_cases ne : left A g d i ≠ right A g d i j
  · simp only [heightTip,if_pos ne,meanHeight]
    exact mean_image blank ha (left_mem hi g d) (right_mem hi hj g d) β g d
      (fun Q => Restore.height Q x β (left A g d i) m)
  simp [heightTip,ne,mean]

end
end V6.FailDraw
