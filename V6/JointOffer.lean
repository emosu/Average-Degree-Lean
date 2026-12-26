import V6.JointRegular
import V6.Patch
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}

def Offer (P : Color V D) (x t : V) (δ i : Fin D) (fixed : Bool) (j n : ℕ) :=
  ∀ B : Finset (Fin D), B.card ≤ n → ∃ Q : Color V D, ∃ K : Finset (Fin D),
    Disjoint B K ∧ K.card ≤ j ∧ (fixed = true → ∀ c ∈ K, c ∉ P.missing x) ∧
    Row.Off P Q x (insert i (insert δ K)) ∧ Q.miss t i

def targets (P : Color V D) (x t : V) (δ : Fin D) (R : Finset (Fin D))
    (fixed : Bool) (j n : ℕ) :=
  R.filter fun i => i ≠ δ ∧ Offer P x t δ i fixed j n

end
end V6.Joint
