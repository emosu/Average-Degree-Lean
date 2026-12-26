import V6.FailLargeCombine
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]
variable {G : Graph V} {S : Finset V} {R : Fin D → V → Finset (V × V)}
open DCount Persist
variable {e : Fin D} {l n : ℕ}
  {F : Space P x y → Fin D → V → Finset (V × V)}
  {wit : Space P x y → V → Finset (Fin D)}
  {α : ℝ}
open Graph Graph.Chain FailCover FailOmit
set_option maxHeartbeats 2800000
variable {β u ε : ℝ} {L : V → ℝ} {marks : Bool}
open Batch Filter Large
variable {δ : ℝ}

/-- Uniform in all large deficiencies and degrees. One level is chosen
before either the vertex function or the price parameter is specified. -/
def UnboundedProduct (D : ℕ) (δ : ℝ) (N : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] {G : Graph V} {P : Color V D} {x y : V} {e : Fin D},
    G.Critical D → Frame G P x y → P.miss y e → N ≤ G.p D x →
    let A := P.missing x
    let l := levels D A.card
    let s := (G.deg x:ℝ)/D
    ∃ n, l/2 ≤ n ∧ n < l ∧ Drop P x y e A n l ∧
      ∀ (α β : ℝ) (L : V → ℝ), 0 ≤ α → α ≤ 2/3 → 0 ≤ β → β ≤ 1 →
      (∀ t, 0 ≤ L t) → (∀ t, L t ≤ reference G D t) → (∀ t, L t ≤ α*D) →
      failurePay G P x y e A n L β ≤ target s (dest P x y e A n) β + δ

theorem unbounded_product (dp : 0 < δ) :
    ∃ N, ∀ᶠ D : ℕ in atTop, UnboundedProduct D δ N := by
  obtain ⟨N,h⟩ := eventual_walk dp
  refine ⟨N,?_⟩
  filter_upwards [eventually_ge_atTop N] with D hd
  intro V inst G P x y e crit frame he hm A l s
  have hk : N ≤ A.card := hm.trans ((Nat.le_succ _).trans_eq (Joint.start_card crit frame).symm)
  have good := h D A.card hd hk
  obtain ⟨n,nn,lo,hi,drop⟩ := Large.choose P x y e A good.1
  refine ⟨n,lo,hi,drop,?_⟩
  intro α β L _ hu bp bu lp cap lb
  exact failure_bound crit frame he good nn drop lp cap
    ((lb x).trans (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))) bp bu

/-- Both regimes of Proposition 6.4. The fixed regime uses the actual
uniform distribution on three reserve colors. -/
theorem proposition_6_4 :
    (∀ m : ℕ, 13 ≤ m → ∀ δ : ℝ, 0 < δ → ∀ᶠ D : ℕ in atTop, FixedProduct D m δ) ∧
    (∀ δ : ℝ, 0 < δ → ∃ N, ∀ᶠ D : ℕ in atTop, UnboundedProduct D δ N) :=
  ⟨fun m hm _ dp => fixed_product m hm dp, fun _ dp => unbounded_product dp⟩

end
end V6.FailWalk