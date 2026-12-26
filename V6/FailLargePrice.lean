import V6.FailFixedProduct
import V6.LevelBounds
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


theorem point_price (q : Data G P x y e false A n) (crit : G.Critical D)
    (hk : 2 < A.card) (sub : P.marks x y ⊆ q.S) (bp : 0 ≤ β) (bu : β ≤ 1) :
    (∑ z ∈ q.S, price β (G.p D z)) + (P.seen q.S q.W).card / (4:ℝ) ≤
    ((P.forcedSet false A q.Z q.W).card : ℝ) +
      max β (1/4) * ((q.S.card:ℝ) - G.p D x) := by
  have h : Fails P x y e false (P.missing x) A q.S q.W :=
    ⟨q.fail.blank,rfl,q.fail.subset,q.fail.all,q.fail.eta,
      fun z hz => q.fail.size z (q.sub hz),fun z hz => q.fail.atZ z (q.sub hz)⟩
  have hd : P.deg x y x ≤ D := (q.frame.deg _).trans_le (crit.cap x)
  have size := witness_count h.blank hd sub h.size (h.witness_empty sub)
  have bound := h.unbounded hd sub hk bp bu
  simp_rw [q.frame.deg] at size bound
  have k : (P.forcedSet false (P.missing x) q.S q.W).card ≤
      (P.forcedSet false A q.Z q.W).card := by
    apply card_le_card
    intro i hi
    obtain ⟨z,hz,iz⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨z,q.sub hz,iz⟩
  have bh : ((P.seen q.S q.W).card:ℝ) + G.p D x ≤ q.S.card := by
    exact_mod_cast (show (P.seen q.S q.W).card + G.p D x ≤ q.S.card by unfold Graph.p; omega)
  have f := mul_le_mul_of_nonneg_right (le_max_left β (1/4))
    (show 0 ≤ (q.S.card:ℝ) - (P.seen q.S q.W).card - G.p D x by linarith)
  have g := mul_le_mul_of_nonneg_right (le_max_right β (1/4)) (Nat.cast_nonneg (α:=ℝ)
    (P.seen q.S q.W).card)
  rw [Nat.cast_add,Nat.cast_one] at bound
  unfold Graph.p at *
  linarith only [bound,bp,f,g,(Nat.cast_le (α:=ℝ)).mpr k]

theorem deficit_small (q : Data G P x y e false A n) (crit : G.Critical D)
    (hk : 2 < A.card) (sub : P.marks x y ⊆ q.S) :
    (∑ z ∈ q.S, (G.p D z:ℝ)) ≤ 2*D := by
  have h := point_price q crit hk sub zero_le_one le_rfl
  have one (m : ℕ) : price 1 m = m := by unfold price; split <;> simp_all
  simp_rw [one,max_eq_left (by norm_num : (1:ℝ) ≥ 1/4)] at h
  have bound : (P.forcedSet false A q.Z q.W).card ≤ D :=
    (card_le_univ _).trans (Fintype.card_fin D).le
  linarith only [h,(Nat.cast_le (α:=ℝ)).mpr bound,(Nat.cast_le (α:=ℝ)).mpr (q.card crit),
    Nat.cast_nonneg (α:=ℝ) (G.p D x),Nat.cast_nonneg (α:=ℝ) (P.seen q.S q.W).card]

end
end V6.FailWalk