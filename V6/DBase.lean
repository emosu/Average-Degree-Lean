import V6.Patch
import V6.LossApplication
import V6.FiveMarks
namespace V6.DCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}

def N (P : Color V D) (x : V) (c : Fin D) (t : V) :=
  ((P.missing x).filter fun i => P.record x i c = some t).card

def Can (P : Color V D) (x y v : V) (j : ℕ) (F : Finset (Fin D)) :=
  P.adj x v ∧ ∃ K : Finset (Fin D), Disjoint K F ∧
    (K ∩ P.missing x).card ≤ j ∧ P.Moves x y v Kᶜ

def Trial (P : Color V D) (x v : V) (g d : Fin D) :=
  ∃ t, t ≠ x ∧ P.edge v t g ∧ P.miss t d

def mixed (P : Color V D) (x y : V) (j : ℕ) (g d : Fin D) :=
  univ.filter fun v => Trial P x v g d ∧ Can P x y v j {g,d}

def triples (P : Color V D) (x y : V) (j : ℕ) (A : Finset V) (g d i : Fin D) :=
  A.filter fun v => Trial P x v g d ∧ Can P x y v j {g,d,i}

end
end V6.DCount
