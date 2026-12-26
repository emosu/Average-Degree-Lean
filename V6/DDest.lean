import V6.DBase
import V6.RowWitness

/-! The two destination rules and the exceptional ordered pairs. -/
namespace V6.DCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}

def FreeAbs (P : Color V D) (x z : V) (e c : Fin D) : Prop :=
  P.miss z c ∧ (P.miss x c ∨ (c ∈ P.outside x e ∧ N P x c z ≤ (P.missing x).card - 3))

def ShortSuccess (P : Color V D) (x z : V) (a e : Fin D) :=
  ∀ F : Finset (Fin D), a ∉ F → e ∉ F → F.card ≤ 2 →
    (F ∩ P.missing x).card ≤ 1 → P.Free x z a e F

def longV (P : Color V D) (x y : V) (e : Fin D) :=
  univ.filter fun v => ∃ a, P.edge x v a ∧
    (P.miss y a ∨ Row.UniformSuccess P x y a e ∨
      ∃ z, P.edge y z a ∧ ∃ c d, c ≠ d ∧ FreeAbs P x z e c ∧ FreeAbs P x z e d)

def shortV (P : Color V D) (x y : V) (e : Fin D) :=
  univ.filter fun v => ∃ a, P.edge x v a ∧
    (P.miss y a ∨ ∃ z, P.edge y z a ∧ ShortSuccess P x z a e)

def Eligible (P : Color V D) (x v : V) (e g d : Fin D) :=
  g ≠ d ∧ g ≠ e ∧ d ≠ e ∧ ¬ P.edge x v g ∧ ¬ P.edge x v d

def except2 (P : Color V D) (x y v : V) (e : Fin D) (j : ℕ) :=
  (univ : Finset (Fin D × Fin D)).filter fun gd =>
    Eligible P x v e gd.1 gd.2 ∧ ¬ Can P x y v j {gd.1,gd.2}

def except3 (P : Color V D) (x y v : V) (e : Fin D) :=
  (univ : Finset (Fin D × Fin D × Fin D)).filter fun p =>
    Eligible P x v e p.1 p.2.1 ∧ p.1 ∈ P.outside x e ∧ p.2.1 ∈ P.outside x e ∧
    p.2.2 ∈ P.missing x ∧ ¬ Can P x y v 1 {p.1,p.2.1,p.2.2}


end
end V6.DCount
