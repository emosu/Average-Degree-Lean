import V6.ArmsBase

namespace V6.Arms
open Color
/-- Statement of Lemma 3.3. The common missing colors are exhibited
by a subset J of the palette. -/
def ForkRule (V : Type) (D : ℕ) : Prop :=
  ∀ {K : Finset (Fin D)} {P : Color V D} {x y z w v t u : V}
    {a b d c f e : Fin D}, Sites x y z w v t u →
    ¬ P.adj x y → ¬ Row.Completes K P x y →
    e ∈ K → a ∈ K → b ∈ K → d ∈ K → c ∈ K → f ∈ K →
    (∀ i ∈ K, i ≠ e → P.miss x i) → P.miss y e →
    P.edge y z a → P.edge z w b → P.edge z v d → P.edge w t c → P.edge v u f →
    ∀ J : Finset (Fin D), 3 ≤ J.card → J ⊆ K → (∀ i ∈ J, P.miss t i ∧ P.miss u i) →
      (4 ≤ J.card ∨ ∀ i ∈ K, P.miss t i ∨ P.miss u i) →
      t ≠ u ∧ c ≠ f ∧ (P.sees t f ∨ P.sees u c)

end V6.Arms
