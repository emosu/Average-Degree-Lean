import V6.FailLargePrice
import V6.FailLarge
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
open Batch
namespace Large
variable (B : Large G P x y e A n marks) {K : ℝ}


def pay (L : V → ℝ) (β : ℝ) :=
  mean (fun Q => ∑ z ∈ B.SZ Q, (T2 G D L z + price β (G.p D z))) / D

def adaptive (Q : Space P x y) := charge G Q.val (B.SZ Q) (B.q Q).omitSet/(D:ℝ)^3

theorem submarks (Q : Space P x y) : Q.val.marks x y ⊆ B.SZ Q := by
  rw [B.SZ_eq]
  split
  · exact Subset.refl _
  exact marks_subset_failures Q.val x y e A A (n+1)

theorem walk_point (crit : G.Critical D) (hk : 2 < A.card) (Q : Space P x y)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ reference G D t)
    (lb : L x ≤ u*D) (bp : 0 ≤ β) (bu : β ≤ 1) :
    (∑ z ∈ B.SZ Q, (T2 G D L z + price β (G.p D z)))/(D:ℝ) ≤
      (B.q Q).mass L/(D:ℝ)^3 + B.adaptive Q + 3/(D:ℝ) +
      (G.deg x/(D:ℝ))*u*((B.SZ Q).card/(D:ℝ)) +
      (Q.val.forcedSet false A (B.q Q).Z (B.chosen Q)).card/(D:ℝ) +
      max β (1/4)*((B.SZ Q).card/(D:ℝ)-(G.p D x:ℝ)/D) := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((crit.deg_pos x).trans_le (crit.cap x))
  let U := B.q Q
  have le (t) := (cap t).trans (ref_le G D t)
  have h := preliminary_normalized (fixed:=false) (α:=0) (S:=U.S) (W:=U.W)
    crit U.frame lp le (by simp) (A:=U.A) (fun z hz => U.edge hz)
    (fun z hz => U.fail.size z (U.sub hz)) e A
  rw [B.first_set Q,sdiff_self,bot_eq_empty] at h
  have e0 : reservedSet G Q.val L U.S ∅ = 0 := by simp [reservedSet]
  rw [e0,zero_div,add_zero,show coeff false 0 = 1/4 by simp [coeff]] at h
  have pricebound := div_le_div_of_nonneg_right
    (point_price U crit hk (B.submarks Q) bp bu) dp.le
  have deficit := div_le_div_of_nonneg_right (deficit_small U crit hk (B.submarks Q))
    (sq_nonneg (D:ℝ))
  rw [show 2*(D:ℝ)/(D:ℝ)^2 = 2/D by field_simp; ring] at deficit
  have units := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (U.card crit) : (U.S.card:ℝ) ≤ D) (sq_nonneg (D:ℝ))
  rw [show (D:ℝ)/(D:ℝ)^2 = 1/D by field_simp; ring] at units
  have ret := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ dp).mpr lb) (by positivity : (0:ℝ) ≤ G.deg x/(D:ℝ)))
    (by positivity : 0 ≤ (U.S.card:ℝ)/D)
  rw [sum_add_distrib,add_div]
  unfold adaptive chosen SZ Data.mass Data.omitSet
  dsimp only [U] at *
  simp only [div_eq_mul_inv] at h pricebound deficit units ret ⊢
  linarith only [h,pricebound,deficit,units,ret]

end Large

end
end V6.FailWalk