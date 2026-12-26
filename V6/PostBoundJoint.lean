import V6.PostBoundBase
import V6.FDirectSaving

/-! The longer range. We retain the common-endpoint terms before
applying the last scalar inequality. -/
namespace V6.DCount.Post
open Color Graph Graph.Chain Finset Dispatch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {D n k j : ℕ} {G : Graph V} {P : Color V D}
  {x y z t : V} {e : Fin D} {d₀ b₀ : ℝ}
  {S : Space P x y → Finset V} {W : Space P x y → V → Finset (Fin D)}
  {a : Space P x y → V → Fin D}

def excess (P : Color V D) (x y : V) (e : Fin D) (W : V → Finset (Fin D))
    (a : V → Fin D) (S : Finset V) (n : ℕ) :=
  ∑ c ∈ P.outside x e, ∑ t,
    Initial.multiplicity P x y e W a S c t * Saving.loss n (N P x c t)

theorem avgR_nonneg : 0 ≤ avgR P x y e S n :=
  div_nonneg (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem excess_mean (hD : 36 ≤ D) (hk : (P.missing x).card = k)
    (hj : j = 1 ∨ j = 2) (eq : k = n+j) (hn : 17 ≤ n) (hd : 0 < d₀)
    (cap : ∀ Q, ((S Q).card:ℝ) ≤ d₀*D) (e : Fin D)
    (W : Space P x y → V → Finset (Fin D)) (a : Space P x y → V → Fin D) :
    Loss.mean (fun Q => excess Q.val x y e (W Q) (a Q) (S Q) n) / (d₀*(D:ℝ)^3) ≤
      Saving.sigma n * (Loss.mean (fun Q => count Q.val x y e (W Q) (a Q) (S Q)) /
        (d₀*(D:ℝ)^3)) + 2*Saving.omega k n*Saving.f D*avgB P x y e k -
        Saving.f D*avgR P x y e S n := by
  have b := avg_mono fun Q : Space P x y =>
    Initial.first_actual (show (Q.val.missing x).card = k by rw [space_A,hk]) hj eq hn y e
      (S Q) hD hd (cap Q) (W Q) (a Q)
  rw [avg_div,avg_sub,avg_add,avg_div,avg_mul,avg_mul,avg_div,avg_mul] at b
  simpa only [mul_div_assoc,excess,count,avgB,avgR] using b

theorem table_bound (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hD : 36 ≤ D) (hk : (P.missing x).card = k) (kl : 11 ≤ k) (hn : 11 ≤ n)
    (hd : 0 < d₀) (cap : ∀ Q, ((S Q).card:ℝ) ≤ d₀*D) :
    Loss.mean (fun Q => ((S Q).card:ℝ) * Saving.omega k n * tableCost Q.val x e) /
      (d₀*(D:ℝ)^3) ≤ Saving.omega k n * (1-2/(D:ℝ)) *
        ((G.deg x:ℝ)/D - 2*(1/(D:ℝ)) - avgB P x y e k) := by
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have op := Saving.omega_pos kl hn
  have step (Q : Space P x y) :
      ((S Q).card:ℝ) * Saving.omega k n * tableCost Q.val x e ≤
        (d₀*D*Saving.omega k n) * tableCost Q.val x e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cap Q) op.le)
      (tableCost_nonneg _ _ _ (by rw [space_A]; omega))
  have b := avg_mono step
  rw [avg_mul] at b
  have cost := table_mean h f he (by omega)
  rw [avg_residual h f he hD hk] at cost
  have m := b.trans (mul_le_mul_of_nonneg_left cost (by positivity))
  refine (div_le_div_of_nonneg_right m (show 0 ≤ d₀*(D:ℝ)^3 by positivity)).trans_eq ?_
  field_simp
  ring

theorem joint_sum (P : Color V D) (x y : V) (e : Fin D) (W : V → Finset (Fin D))
    (a : V → Fin D) (S : Finset V) (hn : 11 ≤ n)
    (ha : ∀ z ∈ S, n ≤ (choices P x (W z) (a z) e).card) :
    count P x y e W a S ≤ later P x e W a S + (S.card:ℝ)*fee P x e n +
      (S.card:ℝ)*Saving.omega (P.missing x).card n * tableCost P x e +
      excess P x y e W a S n := by
  refine (triples_saving P x y e n W a S ha hn).trans_eq ?_
  unfold fee excess later
  ring

end
end V6.DCount.Post