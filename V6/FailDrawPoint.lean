import V6.FailDrawRaw
import V6.FailCostVariation

/-! The common tilted inequality for both failure populations. -/
namespace V6.FailDraw
open Color Finset Loss Persist
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D l n : ℕ} {G : Graph V} {P : Color V D} {x y : V}
  {e : Fin D} {A : Finset (Fin D)} {X Z : Finset V}
  {R : Fin D → V → Finset (V × V)} {W : V → Finset (Fin D)}
  {θ H : Color V D → ℝ} {s : ℝ}
  {F : Space P x y → Fin D → V → Finset (V × V)}
  {wit : Space P x y → V → Finset (Fin D)}


theorem tilt_one {v : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) : FailWalk.tilt s v ≤ 1 := by
  have b : FailWalk.slope s ≤ 1 := by
    unfold FailWalk.slope
    rw [div_le_one (by positivity)]
    linarith
  rw [FailWalk.tilt,div_le_one (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right b hv]

theorem tilted_point (crit : G.Critical D) (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (hs : 0 ≤ s) (hu : s ≤ 1) (ctx : FailWalk.within G X R) (sz : X.card ≤ D)
    (fl : Fails P x y e false A A Z W)
    (ok : ∀ d t, ∀ p ∈ R d t, Allowed P x y e n d t p)
    (tn : ∀ C, 0 ≤ θ C) (wt : θ P = FailWalk.tilt s (X.card/(D:ℝ)))
    (hn : ∀ C, 0 ≤ H C) (hb : ∀ C, H C ≤ D) (cap : quota P x y e n R H) :
    let z := X.card/(D:ℝ)
    (1-68/A.card)*(FailWalk.testCount R/(D:ℝ)^3) +
      FailWalk.affine s z*(s-C (P.pathRecord x A)/D) ≤
    s*FailWalk.affine s z - (P.forcedSet false A Z W).card/(D:ℝ)
      + 3*FailWalk.affine s z/A.card + costs P x A θ H := by
  intro z
  have tu : θ P ≤ 1 := by rw [wt]; exact tilt_one hs (by positivity)
  have price := unbounded_cost ha hk tn tu hn hb cap ok
  rw [wt,signed_tilt] at price
  have cost := div_le_div_of_nonneg_right price (by positivity : 0 ≤ (D:ℝ)^3)
  rw [mul_div_assoc] at cost
  have h := FailWalk.weighted_first crit (outside_within ctx A) fl hk hs hu sz
  change FailWalk.netCharge P x A (outsideOnly A R) s z / (D:ℝ)^3 +
    FailWalk.affine s z*(s-C (P.pathRecord x A)/D) ≤
    s*FailWalk.affine s z - (P.forcedSet false A Z W).card/(D:ℝ)
      + 3*FailWalk.affine s z/A.card at h
  unfold costs
  unfold z at *
  simp only [add_div] at cost ⊢
  linarith only [h,cost]

theorem mean_combine {Ω : Type} [Fintype Ω] (t δ : ℝ) (N U V W : Ω → ℝ)
    (pt : ∀ a, t * N a + U a ≤ V a + W a)
    (est : mean W ≤ mean U + δ) :
    t * mean N ≤ mean V + δ := by
  have h := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun a _ => pt a)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card Ω))
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,add_div,add_div,mul_div_assoc] at h
  unfold mean at *
  linarith only [h,est]

end
end V6.FailDraw
