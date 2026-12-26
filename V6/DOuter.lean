import V6.DDest
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ}

def outer (P : Color V D) (x y v : V) (e : Fin D) (j : ℕ) :=
  ((P.outside x e) ×ˢ (P.outside x e)).filter fun p =>
    p.1 ≠ p.2 ∧ Trial P x v p.1 p.2 ∧
    Can P x y v j {p.1,p.2} ∧ Eligible P x v e p.1 p.2

end
end V6.DCount
