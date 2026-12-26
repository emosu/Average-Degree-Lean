import Mathlib.Logic.Equiv.Basic

/-!
The two sweep rules used in the counting argument for Lemma 2.2.
Here Ω is the space of colorings with the prescribed missing sets, D the
chosen inside colors, T the vertices. Fix one outside color. The symbol
`none` in `a` denotes the star of the paper. In `mi` and `mo` we exclude x.
-/
namespace V6.Loss

structure Sweep (Ω D T : Type*) where
  sw : D → Equiv.Perm Ω
  endPt : Ω → D → Option T
  a : Ω → D → Option T
  mi : Ω → D → T → Prop
  mo : Ω → T → Prop
  first : ∀ ω i t, mi ω i t → ¬ mo (sw i ω) t → endPt ω i = some t ∧ a ω i = none
  second : ∀ ω i t, mo ω t → ¬ mi (sw i ω) i t → a ω i = some t
  off : ∀ ω i t, mi ω i t → mo (sw i ω) t → a (sw i ω) i ≠ some t

end V6.Loss
