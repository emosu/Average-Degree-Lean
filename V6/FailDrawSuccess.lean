import V6.FailDrawOne
/-! A restored terminal is a draw that avoids all three charged losses. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}
variable [Fintype V] {wit : V → Finset (Fin D)}


structure Restored (P : Color V D) (x y z w t : V) (a e β g d i j : Fin D)
    (W : Finset (Fin D)) (l : ℕ) : Prop where
  zw : P.edge z w β
  term : Row.Retain.Terminal P x y z w t (excluded P x a e false W) g
  miss : P.miss t d
  bf : β ∉ excluded P x a e false W
  df : d ∉ excluded P x a e false W
  db : d ≠ β
  draw : Draw P x g d i j
  free : Disjoint ({i,j} : Finset (Fin D)) (insert β (excluded P x a e false W))
  safe : ¬ (FirstLoss P x t g d i j ∨ TableLoss P x y z w t e g d i j l ∨
    RowLoss P x z w t β g d i j)

def restorePrice (P : Color V D) (x y : V) (e : Fin D) (l : ℕ) (W : V → Finset (Fin D))
    (d : Fin D) (t : V) (p : V × V) (i j : Fin D) : ℝ :=
  if ¬ Allowed P x y e l d t p ∧ ∃ a β g, P.edge y p.1 a ∧ Restored P x y p.1 p.2 t a e β g d
      (left (P.missing x) g d i) (right (P.missing x) g d i j) (W p.1) l then 1 else 0

def restoreCount (P : Color V D) (x y : V) (e : Fin D) (l : ℕ) (W : V → Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) : ℝ :=
  ∑ d, ∑ t, ∑ p ∈ R d t, avg (P.missing x) (restorePrice P x y e l W d t p)

def Eligible (P : Color V D) (x y : V) (e : Fin D) (l : ℕ) (W : V → Finset (Fin D))
    (d : Fin D) (t : V) (p : V × V) : Prop :=
  Allowed P x y e l d t p ∨
    ∃ a β g, P.edge y p.1 a ∧ P.edge p.1 p.2 β ∧
      Row.Retain.Terminal P x y p.1 p.2 t (excluded P x a e false (W p.1)) g ∧
      P.miss t d ∧ β ∉ excluded P x a e false (W p.1) ∧
      d ∉ excluded P x a e false (W p.1) ∧ d ≠ β ∧ (W p.1).card ≤ 1

end
end V6.FailDraw
