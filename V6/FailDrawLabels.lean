import V6.FailDrawBase
import V6.FailWeighted

/-! Assigning the output colors to an ordered uniform pair. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}


def left (A : Finset (Fin D)) (g d i : Fin D) : Fin D :=
  if g ∈ A then g else if d ∈ A then d else i

def right (A : Finset (Fin D)) (g d i j : Fin D) : Fin D :=
  if g ∈ A then (if d ∈ A then d else i) else if d ∈ A then i else j

theorem valid (ha : A = P.missing x) (gd : g ≠ d) (hi : i ∈ A)
    (hj : j ∈ A.erase i) (ig : i ≠ g) (id : i ≠ d) :
    Draw P x g d (left A g d i) (right A g d i j) := by
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  subst A
  by_cases gi : g ∈ P.missing x <;> by_cases di : d ∈ P.missing x <;>
    constructor <;> simp [left,right,gi,di,Dispatch.first,hi,hj,ig,id,ji,Ne.symm gd]

theorem outside_first (go : d ∉ P.missing x) (g i j : Fin D) :
    Dispatch.first P x g (left (P.missing x) g d i) (right (P.missing x) g d i j) = i := by
  by_cases gx : g ∈ P.missing x <;> simp [Dispatch.first,left,right,gx,go]

theorem avoids (gi : g ∉ T) (di : d ∉ T) (si : i ∉ T) (sj : j ∉ T)
    (A : Finset (Fin D)) : Disjoint ({left A g d i,right A g d i j} : Finset (Fin D)) T := by
  by_cases gx : g ∈ A <;> by_cases dx : d ∈ A <;> simp [left,right,gx,dx,gi,di,si,sj]

def firstPrice (P : Color V D) (x t : V) (d i : Fin D) : ℝ :=
  if d ∉ P.missing x ∧ P.record x i d = some t then 1 else 0

variable [Fintype V]

def stagePrice (P : Color V D) (x y : V) (e : Fin D) (l : ℕ)
    (d : Fin D) (t : V) (p : V × V) (i j : Fin D) : ℝ :=
  ∑ g, if TableLoss P x y p.1 p.2 t e g d (left (P.missing x) g d i)
      (right (P.missing x) g d i j) l ∧
      left (P.missing x) g d i ≠ right (P.missing x) g d i j then 1 else 0

def rowPrice (P : Color V D) (x : V) (d : Fin D) (t : V) (p : V × V)
    (i j : Fin D) : ℝ :=
  ∑ g, ∑ β, if t ≠ x ∧ RowLoss P x p.1 p.2 t β g d (left (P.missing x) g d i)
      (right (P.missing x) g d i j) ∧
      left (P.missing x) g d i ≠ right (P.missing x) g d i j then 1 else 0

theorem stagePrice_nn (P : Color V D) (x y : V) (e : Fin D) (l : ℕ)
    (d : Fin D) (t : V) (p : V × V) (i j : Fin D) :
    0 ≤ stagePrice P x y e l d t p i j :=
  sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

omit [Fintype V] in
theorem rowPrice_nn (P : Color V D) (x : V) (d : Fin D) (t : V) (p : V × V) (i j : Fin D) :
    0 ≤ rowPrice P x d t p i j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

end
end V6.FailDraw
