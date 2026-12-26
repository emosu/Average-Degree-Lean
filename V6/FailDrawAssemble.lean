import V6.FailDrawPoint
/-! The weighted point estimate survives averaging since the coefficient is affine. -/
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


theorem mean_tilted {Ω : Type} [Fintype Ω] [Nonempty Ω] {s k t D δ : ℝ}
    (N Z T U W : Ω → ℝ) (pt : ∀ a, t * (N a/D^3) + U a ≤
      s*FailWalk.affine s (Z a) - T a + 3*FailWalk.affine s (Z a)/k + W a)
    (price : mean W ≤ mean U + δ) :
    t*(mean N/D^3) ≤ s*FailWalk.affine s (mean Z) - mean T +
      3*FailWalk.affine s (mean Z)/k + δ := by
  have h := mean_combine t δ (fun a => N a/D^3) U
    (fun a => s*FailWalk.affine s (Z a) - T a + 3*FailWalk.affine s (Z a)/k) W pt price
  have q : (Fintype.card Ω:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have eq : mean (fun a => FailWalk.affine s (Z a)) = FailWalk.affine s (mean Z) := by
    unfold mean FailWalk.affine
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,add_div,mul_one,div_self q,
      mul_div_assoc]
  have val : mean (fun a => s*FailWalk.affine s (Z a) - T a + 3*FailWalk.affine s (Z a)/k) =
      s*FailWalk.affine s (mean Z) - mean T + 3*FailWalk.affine s (mean Z)/k := by
    rw [← eq]
    unfold mean
    rw [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,← mul_sum]
    ring
  have lhs : mean (fun a => N a/D^3) = mean N/D^3 := by
    unfold mean
    rw [← sum_div,div_right_comm]
  rwa [lhs,val] at h

theorem tests_assemble (crit : G.Critical D)
    (ha : A = P.missing x) (hk : 2 ≤ A.card) (hs : 0 ≤ s) (hu : s ≤ 1)
    (ok : ∀ Q : Space P x y, ∀ d t, ∀ p ∈ F Q d t, Allowed Q.val x y e n d t p)
    (ctx : ∀ Q : Space P x y, FailWalk.within G (Q.val.failures x y e false A A (n+1)) (F Q))
    (fl : ∀ Q : Space P x y, Fails Q.val x y e false A A
      (Q.val.failures x y e false A A (n+1)) (wit Q))
    {δ : ℝ}
    (price : mean (fun Q : Space P x y => costs Q.val x A
       (fun C => FailWalk.tilt s (countZ C x y e A (n+1)/(D:ℝ)))
       (fun C => countZ C x y e A n)) ≤ mean (fun Q : Space P x y =>
       FailWalk.affine s (countZ Q.val x y e A (n+1)/(D:ℝ))*(s-C (Q.val.pathRecord x A)/D)) + δ) :
    let z := mean (fun Q : Space P x y => countZ Q.val x y e A (n+1)/(D:ℝ))
    (1-68/A.card)*(mean (fun Q => FailWalk.testCount (F Q))/(D:ℝ)^3) ≤
      s*FailWalk.affine s z - mean (fun Q : Space P x y =>
        (Q.val.forcedSet false A (Q.val.failures x y e false A A (n+1)) (wit Q)).card/(D:ℝ))
        + 3*FailWalk.affine s z/A.card + δ := by
  dsimp only
  refine mean_tilted _ _ _ _ _ (fun Q => ?_) price
  have same : A = Q.val.missing x := ha.trans (DCount.space_A Q).symm
  have cp : quota Q.val x y e n (F Q) (fun C => countZ C x y e A n) := by
    rw [same]
    exact quota_failures Q.val x y e n (F Q)
  exact tilted_point (θ := fun C => FailWalk.tilt s (countZ C x y e A (n+1)/(D:ℝ)))
    crit same hk hs hu (ctx Q) (failure_cap _ _ _ _ _ _ _ _) (fl Q) (ok Q)
    (fun C => FailWalk.tilt_nonneg hs (by unfold countZ; positivity)) rfl
    (fun C => Nat.cast_nonneg _) (fun C => Nat.cast_le.mpr (failure_cap _ _ _ _ _ _ _ _)) cp

theorem marks_assemble (crit : G.Critical D) (blank : P.Blank x y)
    (ha : A = P.missing x) (hk : 2 ≤ A.card) (hs : 0 ≤ s) (hu : s ≤ 1)
    (ok : ∀ Q : Space P x y, ∀ d t, ∀ p ∈ F Q d t, Allowed Q.val x y e n d t p)
    (ctx : ∀ Q : Space P x y, FailWalk.within G (Q.val.marks x y) (F Q))
    (fl : ∀ Q : Space P x y, Fails Q.val x y e false A A
      (Q.val.failures x y e false A A (n+1)) (wit Q))
    (price : mean (fun Q : Space P x y => costs Q.val x A
      (fun _ => FailWalk.tilt s (A.card/(D:ℝ))) (fun _ => A.card)) ≤
      mean (fun Q : Space P x y =>
        FailWalk.affine s (A.card/(D:ℝ))*(s-C (Q.val.pathRecord x A)/D))) :
    let z := A.card/(D:ℝ)
    (1-68/A.card)*(mean (fun Q => FailWalk.testCount (F Q))/(D:ℝ)^3) ≤
      s*FailWalk.affine s z - mean (fun Q : Space P x y =>
        (Q.val.forcedSet false A (Q.val.failures x y e false A A (n+1)) (wit Q)).card/(D:ℝ))
        + 3*FailWalk.affine s z/A.card := by
  intro z
  have eq : mean (fun _ : Space P x y => z) = z := by
    rw [mean,sum_const,nsmul_eq_mul,card_univ,
        mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']
  rw [← eq,← add_zero (s*_ - _ + _)]
  refine mean_tilted _ _ _ _ _ (fun Q => ?_) (price.trans_eq (add_zero _).symm)
  have same : A = Q.val.missing x := ha.trans (DCount.space_A Q).symm
  have sz : (Q.val.marks x y).card = A.card := (marks_card (blank.transfer Q.property.1)).trans
    (congrArg card same.symm)
  have upper : A.card ≤ D := (card_le_univ _).trans (Fintype.card_fin D).le
  have cp : quota Q.val x y e n (F Q) (fun _ => (A.card:ℝ)) := by
    rw [same]
    exact quota_marks (blank.transfer Q.property.1) e n (fun d t p m => (ctx Q d t p m).1)
  have pt := tilted_point (θ := fun _ => FailWalk.tilt s (A.card/(D:ℝ))) crit same hk hs hu
    (ctx Q) (sz.le.trans upper) (fl Q) (ok Q) (fun _ => FailWalk.tilt_nonneg hs (by positivity))
    (by rw [sz]) (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_le.mpr upper) cp
  rw [sz] at pt
  exact pt

end
end V6.FailDraw
