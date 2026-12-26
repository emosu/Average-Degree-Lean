import V6.FailCoverHit

/-! Expected contribution of a family of selected paths with bounded
two-color packing number. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

variable {b : ℕ} {K : ℝ}
open Filter
open scoped Topology

def familyRate (b : ℕ) (K : ℝ) (D : ℕ) := 4*(b:ℝ)/D + FailOmit.rate (2*b) K D

theorem familyRate_zero (b : ℕ) (K : ℝ) : Tendsto (familyRate b K) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a := hn.inv_tendsto_atTop.const_mul (4*(b:ℝ))
  unfold familyRate
  simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero,zero_add] using
    a.add (FailOmit.rate_zero (2*b) K)

theorem family_mean (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (q : ∀ Q : Space P x y, Data G Q.val x y e fixed R l)
    (cap : ∀ t, L t ≤ G.p D t)
    (J : V → ℝ) (jp : ∀ t, 0 ≤ J t)
    (lg : ∀ t, (log D)^2 < (G.p D t:ℝ) → (log D)^2-1 ≤ J t)
    (avg : mean (fun Q => ∑ z ∈ (q Q).S, DCount.T2 G D J z) / D ≤ K)
    (E : Space P x y → V → Finset (V × V))
    (sub : ∀ Q, ∀ z ∈ (q Q).S, E Q z ⊆ (q Q).paths z)
    (bound : ∀ Q, ∀ z ∈ (q Q).S, (q Q).bounded z (E Q z) b) :
    mean (fun Q => ∑ z ∈ (q Q).S, ∑ p ∈ E Q z, L p.2)/(D:ℝ)^3 ≤
      familyRate b K D := by
  choose F sz cost using fun Q => (q Q).family_fee cap (E Q) (sub Q) (bound Q)
  have adj := adaptive_bounded h f hd J jp lg (fun Q => (q Q).S) F (2*b)
    (fun Q => (q Q).subset) sz avg
  have pre := mean_linear_bound (fun Q => ∑ z ∈ (q Q).S, ∑ p ∈ E Q z, L p.2)
    (fun Q : Space P x y => charge G Q.val (q Q).S (F Q))
    (fun _ => 0) 0 (4*b*(D:ℝ)*D) (fun Q => by
      rw [zero_mul,add_zero,add_comm]
      exact (cost Q).trans (add_le_add
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((q Q).card h)) (by positivity)) le_rfl))
  rw [zero_mul,add_zero,add_comm _ (4*b*(D:ℝ)*D)] at pre
  have dp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  refine (div_le_div_of_nonneg_right pre (pow_nonneg dp.le 3)).trans ?_
  rw [add_div,familyRate]
  refine add_le_add (le_of_eq ?_) adj
  field_simp
  ring

end
end V6.FailCover
