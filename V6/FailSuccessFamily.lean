import V6.FailSuccessTotal
import V6.FailLargeBound

/-! Expected mass from successes on all selected paths. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}


open FailDraw
variable {ε K : ℝ}

theorem success_mean (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (q : ∀ Q : Space P x y, Data G Q.val x y e false R l)
    (hp : 0 < ε) (hk : 2 ≤ (P.missing x).card)
    (hkε : 271 ≤ ε*(P.missing x).card) (ll : 40 ≤ l)
    (J : V → ℝ) (jp : ∀ t, 0 ≤ J t)
    (lg : ∀ t, (log D)^2 < (G.p D t:ℝ) → (log D)^2-1 ≤ J t)
    (avg : mean (fun Q => ∑ z ∈ (q Q).S, DCount.T2 G D J z) / D ≤ K) :
    mean (fun Q => (q Q).successTotal)/(D:ℝ)^3 ≤
      familyRate ⌈24/((ε/2)/2)^6⌉₊ K D + 2*ε := by
  have hkQ (Q : Space P x y) : 2 ≤ (Q.val.missing x).card := by
    rw [DCount.space_A]
    exact hk
  have bound (Q : Space P x y) (z : V) (hz : z ∈ (q Q).S) :
      (q Q).bounded z ((q Q).busy ε z) ⌈24/((ε/2)/2)^6⌉₊ := by
    exact (q Q).large_bounded hz hp (hkQ Q) (by rw [DCount.space_A]; exact hkε) ll
      (filter_subset _ _) (fun _ m => (mem_filter.mp m).2)
  have u := family_mean (L := fun t => (G.p D t:ℝ)) h f hd q
    (fun _ => le_rfl) J jp lg avg (fun Q => (q Q).busy ε)
    (fun Q z _ => filter_subset _ _) bound
  have pre := mean_linear_bound (fun Q => (q Q).successTotal)
    (fun Q => ∑ z ∈ (q Q).S, ∑ p ∈ (q Q).busy ε z, (G.p D p.2:ℝ))
    (fun _ => 0) 0 (2*ε*(D:ℝ)^3) (fun Q => by
      rw [zero_mul,add_zero]
      exact (q Q).success_split h (hkQ Q) hp)
  rw [zero_mul,add_zero] at pre
  have dp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  refine (div_le_div_of_nonneg_right pre (pow_nonneg dp.le 3)).trans ?_
  rw [add_div,mul_div_cancel_right₀ _ (pow_pos dp 3).ne']
  exact add_le_add u le_rfl

end
end V6.FailCover
