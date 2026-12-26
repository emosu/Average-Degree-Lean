import V6.FailSuccessFamily
import V6.FailDrawTotal

/-! Transfer the success estimate to all unpaid tests and add the
normalized error for the exceptional restorations. -/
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

theorem usable_mean (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (q : ∀ Q : Space P x y, Data G Q.val x y e false R l)
    (hp : 0 < ε) (hk : 2 ≤ (P.missing x).card)
    (hkε : 271 ≤ ε*(P.missing x).card) (ll : 40 ≤ l)
    (J : V → ℝ) (jp : ∀ t, 0 ≤ J t)
    (lg : ∀ t, (log D)^2 < (G.p D t:ℝ) → (log D)^2-1 ≤ J t)
    (avg : mean (fun Q => ∑ z ∈ (q Q).S, DCount.T2 G D J z) / D ≤ K) (δ : ℝ) :
    mean (fun Q : Space P x y => usableCount Q.val x y e l (q Q).W
      (unpaid Q.val x y e l ((q Q).fullTests δ)))/(D:ℝ)^3 ≤
      familyRate ⌈24/((ε/2)/2)^6⌉₊ K D + 2*ε := by
  refine le_trans ?_ (success_mean h f hd q hp hk hkε ll J jp lg avg)
  unfold mean
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun Q _ => ?_) (by positivity)) (by positivity)
  exact (q Q).usable_total (by rw [DCount.space_A]; exact hk) ((q Q).unpaid_path δ)

theorem restore_mean (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (q : ∀ Q : Space P x y, Data G Q.val x y e false R l)
    (hp : 0 < ε) (hk : 200 ≤ (P.missing x).card)
    (hkε : 271 ≤ ε*(P.missing x).card) (ll : 40 ≤ l)
    (J : V → ℝ) (jp : ∀ t, 0 ≤ J t)
    (lg : ∀ t, (log D)^2 < (G.p D t:ℝ) → (log D)^2-1 ≤ J t)
    (avg : mean (fun Q => ∑ z ∈ (q Q).S, DCount.T2 G D J z) / D ≤ K) :
    mean (fun Q : Space P x y => restoreCount Q.val x y e l (q Q).W
      ((q Q).fullTests ε))/(D:ℝ)^3 ≤
      familyRate ⌈24/((ε/2)/2)^6⌉₊ K D + 2*ε + 800/ε/(P.missing x).card := by
  have cap := (card_le_univ (P.missing x)).trans (Fintype.card_fin _).le
  have big : 200 ≤ ε*D := (show (200:ℝ) ≤ 271 by norm_num).trans (hkε.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cap) hp.le))
  have wt (Q : Space P x y) (d : Fin D) (t : V) (p : V × V)
      (m : p ∈ (q Q).fullTests ε d t) (a : Fin D) (ha : Q.val.edge y p.1 a) :
      Q.val.witness x y p.1 a e false (P.missing x) (P.missing x) (l+1) ((q Q).W p.1) := by
    have s := (q Q).full_wt ε d t p m a ha
    exact (congrArg₂ (fun A I => Q.val.witness x y p.1 a e false A I (l+1) ((q Q).W p.1))
      (DCount.space_A Q) (((q Q).fail.all rfl).trans (DCount.space_A Q))).mp s
  exact (mean_restore_bound f.B rfl hk hp big (fun Q => (q Q).W)
    (fun Q => (q Q).fullTests ε) (fun Q => (q Q).full_heavy ε) wt).trans
    (add_le_add (usable_mean h f hd q hp (by omega) hkε ll J jp lg avg ε) le_rfl)

end
end V6.FailCover
