import V6.AsAuxReady
import V6.AsSlack

/-! Express the finite error budgets using the common cutoff. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {G : Graph V} {D : ℕ} {x y z : V}
    {P : Color V D} {e : Fin D} {I : Finset (Fin D)} {ε : ℝ}

variable {M : ℕ}

theorem roots_error (r : Conditions D M ε) :
    12*(18*ε + 28/D + 8*M/D) + 22*(24*ε + 24*M/Real.log D) ≤ 1800*ε := by
  have t := r.small
  rw [Nat.cast_add,Nat.cast_one,add_div] at t
  rw [show (28:ℝ)/D = 28*(1/D) by ring,mul_div_assoc,mul_div_assoc]
  linarith only [t,r.dirty,r.ep,show (0:ℝ) ≤ M/D by positivity]

theorem aux_small (r : Conditions D M ε) (h : G.Critical D) (c : ∀ x, Choice G D x ε) :
    (∑ x, R G D x * Weights.G (c x).q) ≤
      2*(∑ x, Weights.W (G.p D x)*Q G D x) - (11/40)^2*(∑ x, (T G D (R G D) x)^2) +
        Uni.energy (D' G D) (fun y => 6/25*N G D c y) +
        1300*ε*Fintype.card V := by
  have t := r.small
  rw [Nat.cast_add,Nat.cast_one,add_div] at t
  have hp := r.prices 13 (Nat.succ_le_succ r.hm)
  have k : 50*ε + 20*FailWalk.priceError D 13 + 1000/D +
       4*(24*ε + 24*M/Real.log D) ≤ 1300*ε := by
    rw [show (1000:ℝ)/D = 1000*(1/D) by ring,mul_div_assoc]
    linarith only [t,r.dirty,hp,r.ep,show (0:ℝ) ≤ M/D by positivity]
  have s := R_slack M h (le_trans (by decide) r.hd) r.ep.le
  have u := mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  linarith only [aux_ready r h c,s,u]

end
end V6.Asym
