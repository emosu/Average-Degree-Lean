import V6.AsAuxQ
import V6.AsAuxDest
import V6.AsAuxN

/-! Auxiliary contribution from deficiencies three through twelve.
The loss in each finite graph is displayed separately from the error
in choosing a common set of destinations. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {G : Graph V} {D : ℕ} {x y z : V}
    {P : Color V D} {e : Fin D} {I : Finset (Fin D)} {ε : ℝ}

open Aux FailWalk

theorem aux (h : G.Critical D) (hd : 20 ≤ D) (ep : 0 ≤ ε)
    (c : ∀ x, Choice G D x ε) (E : V → ℝ) (En : ∀ x, 0 ≤ E x)
    (bad : ∀ x, 3 ≤ G.p D x → G.p D x ≤ 12 →
      (((G.N x).filter fun y => ¬ Tp G D y ≤ Real.log D).card:ℝ)/D ≤ E x)
    (ok : ∀ x, 3 ≤ G.p D x → G.p D x ≤ 12 →
      ∀ y ∈ G.N x, Tp G D y ≤ Real.log D →
      ∃ (P : Color V D) (e : Fin D) (I : Finset (Fin D)) (l : ℕ),
        Frame G P x y ∧ P.miss y e ∧ I ⊆ P.missing x ∧ 0 < I.card ∧
        mean (fun Q : Space P x y => spot D (Joint.candidates Q.val x y e true I l))
          ≤ (c x).q + E x) :
    (∑ x, R G D x * Weights.G (c x).q) ≤
      2*(∑ x, Weights.W (G.p D x)*Q G D x) - (11/40)^2*(∑ x, (T G D (R G D) x)^2) +
        Uni.energy (D' G D) (fun y => 6/25*N G D c y) +
        (50*ε + 20*priceError D 13 + 1000/D)*Fintype.card V + 4*(∑ x, R G D x * E x) := by
  let u := 2*ε + priceError D 13 + 41/D
  have one (x) :
      R G D x * Weights.G (c x).q ≤
        R G D x*(4*(11/40)-T G D (T G D (auxF G D)) x) +
        R G D x*((∑ y ∈ (c x).X, reward G D y)/D) +
        u*R G D x + 4*(R G D x * E x) := by
    by_cases m : 3 ≤ G.p D x ∧ G.p D x ≤ 12
    · have tt := second_cost h hd ep m.2 (c x) (En x) (bad x m.1 m.2) (ok x m.1 m.2)
      have rr := reward_bound h hd ep (c x)
      have s : Weights.G (c x).q ≤
          4*(11/40)-T G D (T G D (auxF G D)) x +
            ((∑ y ∈ (c x).X, reward G D y)/D) + u + 4*E x := by
        unfold u Weights.G
        unfold rewardBound at rr
        rw [show (41:ℝ)/D = 40/D+1/D by ring]
        linarith only [tt,rr]
      exact (mul_le_mul_of_nonneg_left s (R_nonneg G D x)).trans_eq (by ring)
    simp [R,Weights.R,m]
  have total := sum_le_sum (s:=univ) fun x _ => one x
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at total
  have pn := price_nn hd
  have up : 0 ≤ u := by unfold u; positivity
  have raw := total.trans (add_le_add (add_le_add (add_le_add (auxq h)
    (energy_n h c)) (mul_le_mul_of_nonneg_left (sum_R h) up)) le_rfl)
  have k : (320:ℝ)/D + u*12 ≤ 50*ε + 20*priceError D 13 + 1000/D := by
    unfold u
    rw [show (320:ℝ)/D = 320*(1/D) by ring,show (41:ℝ)/D = 41*(1/D) by ring,
      show (1000:ℝ)/D = 1000*(1/D) by ring]
    linarith only [ep,pn,show (0:ℝ) ≤ 1/D by positivity]
  have fin := mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  linarith only [raw,fin]

end
end V6.Asym
