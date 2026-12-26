import V6.FailDrawOneExtra
import V6.FailDrawPoint
/-! The ordinary weighted estimate with an allowance for restored draws. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}
variable [Fintype V] {wit : V → Finset (Fin D)}

variable {v : ℝ} {θ H : Color V D → ℝ}

theorem raw_extra (ha : A = P.missing x) (hk : 2 ≤ A.card) (hn : 0 ≤ v) (hu : v ≤ 1)
    (ok : ∀ d t, ∀ p ∈ R d t, Eligible P x y e l wit d t p) :
    (1-68/A.card)*FailWalk.testCount R ≤ signed P x A R v +
      rawBill A R v (stagePrice P x y e l) + rawBill A R v (rowPrice P x) +
      2*restoreCount P x y e l wit R := by
  unfold FailWalk.testCount signed rawBill restoreCount
  rw [← ha]
  simp only [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun d _ => sum_le_sum fun t _ => ?_
  let c := if d ∈ A then (1:ℝ) else 1+v
  let F := freq (P.pathRecord x A d) t
  have cp : 0 ≤ c := by unfold c; split <;> linarith
  have cu : c ≤ 2 := by unfold c; split <;> linarith
  have one (p) (hp : p ∈ R d t) :
      1 - 68/(A.card:ℝ) ≤ (c*F - (c-1)) +
        c*avg A (stagePrice P x y e l d t p) + c*avg A (rowPrice P x d t p) +
        2*avg A (restorePrice P x y e l wit d t p) := by
    have h := mul_le_mul_of_nonneg_left ((ok _ _ _ hp).average ha hk) cp
    unfold price at h
    have u := mul_le_mul_of_nonneg_right cu (by positivity : 0 ≤ 34/(A.card:ℝ))
    have r := mul_le_mul_of_nonneg_right cu (avg_nonneg
      (f:=restorePrice P x y e l wit d t p) hk (fun _ _ _ _ => ite_nonneg zero_le_one le_rfl))
    unfold F
    simp only [div_eq_mul_inv] at h u r ⊢
    linarith only [h,u,r]
  have h := sum_le_sum one
  rw [sum_const,nsmul_eq_mul,mul_comm _ (1-68/(A.card:ℝ)),sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul] at h
  refine h.trans_eq ?_
  by_cases q : d ∈ A
  · have z : F = 0 := FailWalk.f₁_inside q
    simp [outsideOnly,c,q,z]
  simp only [outsideOnly,c,q,if_false,F]
  ring

theorem unbounded_cost_extra (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (tn : ∀ C, 0 ≤ θ C) (tu : θ P ≤ 1) (hn : ∀ C, 0 ≤ H C) (hu : ∀ C, H C ≤ D)
    (cap : quota P x y e l R H) (ok : ∀ d t, ∀ p ∈ R d t, Eligible P x y e l wit d t p) :
    (1-68/A.card)*FailWalk.testCount R ≤ signed P x A R (θ P) +
      tableSum P x A θ H + rowSum P x A θ + tableErr P x A θ + rowErr P x A θ +
      2*restoreCount P x y e l wit R :=
  (raw_extra ha hk (tn P) tu ok).trans ((add_le_add (add_le_add
    (add_le_add le_rfl (stage_raw ha hk tn hn hu cap)) (row_raw ha hk tn R)) le_rfl).trans_eq (by ring))

end
end V6.FailDraw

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

theorem tilted_point_extra (crit : G.Critical D) (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (hs : 0 ≤ s) (hu : s ≤ 1) (ctx : FailWalk.within G X R) (sz : X.card ≤ D)
    (fl : Fails P x y e false A A Z W)
    (ok : ∀ d t, ∀ p ∈ R d t, Eligible P x y e n W d t p)
    (tn : ∀ C, 0 ≤ θ C) (wt : θ P = FailWalk.tilt s (X.card/(D:ℝ)))
    (hn : ∀ C, 0 ≤ H C) (hb : ∀ C, H C ≤ D) (cap : quota P x y e n R H) :
    let z := X.card/(D:ℝ)
    (1-68/A.card)*(FailWalk.testCount R/(D:ℝ)^3) +
      FailWalk.affine s z*(s-C (P.pathRecord x A)/D) ≤
    s*FailWalk.affine s z - (P.forcedSet false A Z W).card/(D:ℝ)
      + 3*FailWalk.affine s z/A.card + (costs P x A θ H + 2*(restoreCount P x y e n W R/(D:ℝ)^3)) := by
  intro z
  have tu : θ P ≤ 1 := by rw [wt]; exact tilt_one hs (by positivity)
  have price := unbounded_cost_extra ha hk tn tu hn hb cap ok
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
  simp only [add_div,mul_div_assoc] at cost h ⊢
  linarith only [h,cost]


end
end V6.FailDraw
