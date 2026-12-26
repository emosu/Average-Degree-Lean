import V6.AsAuxBlank
import V6.AsAuxTerminal

/-! The chosen part uses the terminal bound. Outside the chosen set,
use the failure estimate for a good neighbor and the uniform bound elsewhere. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {G : Graph V} {D : ℕ} {x y z : V}
    {P : Color V D} {e : Fin D} {I : Finset (Fin D)} {ε : ℝ}

namespace Aux

open FailWalk
variable {b : ℝ}

def Supply (G : Graph V) (D : ℕ) (x y : V) (v : ℝ) : Prop :=
  ∃ (P : Color V D) (e : Fin D) (I : Finset (Fin D)) (l : ℕ),
    Frame G P x y ∧ P.miss y e ∧ I ⊆ P.missing x ∧ 0 < I.card ∧
    mean (fun Q : Space P x y => spot D (candidates Q.val x y e true I l)) ≤ v

theorem neighbor (h : G.Critical D) (hd : 20 ≤ D) (good : Tp G D y ≤ Real.log D)
    (size : G.p D x ≤ 12) (ok : Supply G D x y b) :
    T G D (auxF G D) y ≤ Weights.σ*(1+priceError D 13) + Weights.H*b + 28/D := by
  obtain ⟨P,e,I,l,f,he,sub,hi,rate⟩ := ok
  let Z (Q : Space P x y) := Q.val.failures x y e true (P.missing x) I l
  let A (Q : Space P x y) := (∑ z ∈ Z Q, (G.p D z:ℝ))/D
  let B (Q : Space P x y) := spot D (Q.val.destSet x y (Z Q))
  have cm : mean B ≤ b := by
    simpa only [candidates,DCount.space_A] using rate
  have am : mean A ≤ 1 + priceError D 13 := neighbor_price h hd f good size he sub hi l
  have m := mean_linear_bound (fun _ : Space P x y => T G D (auxF G D) y)
    (fun Q => Weights.σ * A Q) B Weights.H (28/D)
    (fun Q => neighbor_point h (f.transfer Q.property.1) size (Z Q))
  have pos : (Fintype.card (Space P x y):ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  unfold mean at m
  rw [sum_const,nsmul_eq_mul,card_univ,mul_div_cancel_left₀ _ pos,← mul_sum,mul_div_assoc] at m
  exact m.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left am constants.1)
    (mul_le_mul_of_nonneg_left cm constants.2.2.1)) le_rfl)

theorem all_neighbors (h : G.Critical D) (y : V) :
    T G D (auxF G D) y ≤ Weights.H := by
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr ((h.deg_pos y).trans_le (h.cap y))
  refine (T_mono G D (fun t => (F_bounds G D t).2.2) y).trans ?_
  rw [T_const,div_le_iff₀ dp,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.cap y)) constants.2.2.1

theorem outside_cost (h : G.Critical D) (hd : 20 ≤ D) (size : G.p D x ≤ 12)
    (c : Choice G D x ε) (bn : 0 ≤ b)
    (bad : (((G.N x).filter fun y => ¬ Tp G D y ≤ Real.log D).card:ℝ)/D ≤ b)
    (ok : ∀ y ∈ G.N x, Tp G D y ≤ Real.log D → Supply G D x y (c.q + b)) :
    (∑ y ∈ G.N x \ c.X, T G D (auxF G D) y)/D ≤
      (1-c.q)*(Weights.σ + Weights.H*c.q) + priceError D 13 + 4*b + 28/D := by
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  let U := G.N x \ c.X
  let a := Weights.σ + Weights.H * c.q
  let r := priceError D 13 + 2*b + 28/D
  obtain ⟨sp,su,hp,hu⟩ := constants
  have pn := price_nn hd
  have qn := c.bounds.1
  have ap : 0 ≤ a := by unfold a; positivity
  have rp : 0 ≤ r := by unfold r; positivity
  have le (y : V) (hy : y ∈ U) :
      T G D (auxF G D) y ≤ a + r + (if ¬ Tp G D y ≤ Real.log D then 2 else 0) := by
    split
    · exact (all_neighbors h _).trans (hu.trans (le_add_of_nonneg_left (add_nonneg ap rp)))
    next good =>
      have hy' := (mem_sdiff.mp hy).1
      have p := neighbor h hd (of_not_not good) size (ok _ hy' (of_not_not good))
      unfold a r
      linarith only [p,mul_le_mul_of_nonneg_right su pn,mul_le_mul_of_nonneg_right hu bn]
  have us : (U.card:ℝ)/D ≤ 1-c.q := by
    rw [le_sub_iff_add_le,Choice.q,spot,← add_div,div_le_one dp,← Nat.cast_add,Nat.cast_le]
    rw [show U = G.N x \ c.X from rfl,card_sdiff_add_card_eq_card c.sub]
    exact h.cap x
  have unit : (U.card:ℝ)/D ≤ 1 := us.trans (sub_le_self _ qn)
  have cost : (((U.filter fun y => ¬ Tp G D y ≤ Real.log D).card:ℝ)/D) ≤ b :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ sdiff_subset))) dp.le).trans bad
  have bill := div_le_div_of_nonneg_right (sum_le_sum le) dp.le
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul,add_div,
    ← div_mul_eq_mul_div,← div_mul_eq_mul_div,mul_add] at bill
  unfold r at *
  unfold a at *
  linarith only [bill,mul_le_mul_of_nonneg_right us ap,mul_le_mul_of_nonneg_right unit rp,cost]

theorem second_cost (h : G.Critical D) (hd : 20 ≤ D) (ep : 0 ≤ ε) (size : G.p D x ≤ 12)
    (c : Choice G D x ε) (bn : 0 ≤ b)
    (bad : (((G.N x).filter fun y => ¬ Tp G D y ≤ Real.log D).card:ℝ)/D ≤ b)
    (ok : ∀ y ∈ G.N x, Tp G D y ≤ Real.log D → Supply G D x y (c.q + b)) :
    T G D (T G D (auxF G D)) x ≤
      Weights.σ + Weights.H*c.q*(1-c.q) + ε + priceError D 13 + 4*b + 40/D := by
  have gap := outside_cost h hd size c bn bad ok
  have chosen := chosen_F h hd ep c
  change (∑ y ∈ G.N x, T G D (auxF G D) y)/D ≤ _
  rw [← sum_sdiff c.sub,add_div]
  have shift := mul_le_mul_of_nonneg_right constants.2.1
    (show (0:ℝ) ≤ ε + 12/D by positivity)
  rw [show (40:ℝ)/D = 12/D + 28/D by ring]
  linarith only [gap,chosen,shift]

end Aux
end
end V6.Asym
