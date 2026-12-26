import V6.ArmsBase
namespace V6.Arms
open Color

/-- Two selected arms. The four common spare colors avoid all five edge
colors. The terminal vertices may coincide. -/
def PairRule (V : Type) (D : ℕ) : Prop :=
  ∀ {K : Finset (Fin D)} {P : Color V D} {x y z w v t u : V}
    {a b d c f e : Fin D}, Sites x y z w v t u → Palette K a b d c f →
    ¬ P.adj x y → e ∈ K → (∀ i ∈ K, i ≠ e → P.miss x i) → P.miss y e →
    P.edge y z a → P.edge z w b → P.edge z v d → P.edge w t c → P.edge v u f →
    (t = u ∨ (P.miss t f ∧ P.miss u c)) →
    ∀ J : Finset (Fin D), 4 ≤ J.card → J ⊆ K →
      (∀ i ∈ J, P.miss t i ∧ P.miss u i) →
      a ∉ J → b ∉ J → d ∉ J → c ∉ J → f ∉ J → Row.Completes K P x y

end V6.Arms
