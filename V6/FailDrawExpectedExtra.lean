import V6.FailDrawRawExtra
import V6.FailDrawExpected

/-! The mean unbounded estimate retaining the successful draws separately. -/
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


theorem mean_tilted_extra {Ω : Type} [Fintype Ω] [Nonempty Ω] {s k t D δ : ℝ}
    (N Z T U W E : Ω → ℝ) (pt : ∀ a, t * (N a/D^3) + U a ≤
      s*FailWalk.affine s (Z a) - T a + 3*FailWalk.affine s (Z a)/k + (W a + 2*(E a/D^3)))
    (price : mean W ≤ mean U + δ) :
    t*(mean N/D^3) ≤ s*FailWalk.affine s (mean Z) - mean T +
      3*FailWalk.affine s (mean Z)/k + δ + 2*(mean E/D^3) := by
  rw [add_assoc _ δ]
  refine mean_tilted N Z T U (fun a => W a + 2*(E a/D^3)) pt ?_
  rw [← add_assoc]
  refine (le_of_eq ?_).trans (add_le_add price le_rfl)
  unfold mean
  rw [sum_add_distrib,← mul_sum,← sum_div]
  ring

theorem tests_assemble_extra (crit : G.Critical D)
    (ha : A = P.missing x) (hk : 2 ≤ A.card) (hs : 0 ≤ s) (hu : s ≤ 1)
    (ok : ∀ Q : Space P x y, ∀ d t, ∀ p ∈ F Q d t, Eligible Q.val x y e n (wit Q) d t p)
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
        + 3*FailWalk.affine s z/A.card + δ +
          2*(mean (fun Q : Space P x y => restoreCount Q.val x y e n (wit Q) (F Q))/(D:ℝ)^3) := by
  dsimp only
  refine mean_tilted_extra _ _ _ _ _ _ (fun Q => ?_) price
  have same : A = Q.val.missing x := ha.trans (DCount.space_A Q).symm
  have cp : quota Q.val x y e n (F Q) (fun C => countZ C x y e A n) := by
    rw [same]
    exact quota_failures Q.val x y e n (F Q)
  exact tilted_point_extra (θ := fun C => FailWalk.tilt s (countZ C x y e A (n+1)/(D:ℝ)))
    crit same hk hs hu (ctx Q) (failure_cap _ _ _ _ _ _ _ _) (fl Q) (ok Q)
    (fun C => FailWalk.tilt_nonneg hs (by unfold countZ; positivity)) rfl
    (fun C => Nat.cast_nonneg _) (fun C => Nat.cast_le.mpr (failure_cap _ _ _ _ _ _ _ _)) cp


theorem marks_assemble_extra (crit : G.Critical D) (blank : P.Blank x y)
    (ha : A = P.missing x) (hk : 2 ≤ A.card) (hs : 0 ≤ s) (hu : s ≤ 1)
    (ok : ∀ Q : Space P x y, ∀ d t, ∀ p ∈ F Q d t, Eligible Q.val x y e n (wit Q) d t p)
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
        + 3*FailWalk.affine s z/A.card +
          2*(mean (fun Q : Space P x y => restoreCount Q.val x y e n (wit Q) (F Q))/(D:ℝ)^3) := by
  intro z
  have eq : mean (fun _ : Space P x y => z) = z := by
    rw [mean,sum_const,nsmul_eq_mul,card_univ,
        mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']
  rw [← eq,← add_zero (s*_ - _ + _)]
  refine mean_tilted_extra _ _ _ _ _ _ (fun Q => ?_) (price.trans_eq (add_zero _).symm)
  have same : A = Q.val.missing x := ha.trans (DCount.space_A Q).symm
  have sz : (Q.val.marks x y).card = A.card := (marks_card (blank.transfer Q.property.1)).trans
    (congrArg card same.symm)
  have upper : A.card ≤ D := (card_le_univ _).trans (Fintype.card_fin D).le
  have cp : quota Q.val x y e n (F Q) (fun _ => (A.card:ℝ)) := by
    rw [same]
    exact quota_marks (blank.transfer Q.property.1) e n (fun d t p m => (ctx Q d t p m).1)
  have pt := tilted_point_extra (θ := fun _ => FailWalk.tilt s (A.card/(D:ℝ))) crit same hk hs hu
    (ctx Q) (sz.le.trans upper) (fl Q) (ok Q) (fun _ => FailWalk.tilt_nonneg hs (by positivity))
    (by rw [sz]) (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_le.mpr upper) cp
  rw [sz] at pt
  exact pt

theorem expected_tests_extra (crit : G.Critical D) (blank : P.Blank x y)
    (ha : A = P.missing x) (hk : 2 ≤ A.card) (os : (Aᶜ.card:ℝ) ≤ s*D)
    (hs : 0 ≤ s) (hu : s ≤ 1) (hl : 0 < l)
    (drop : mean (fun Q : Space P x y => countZ Q.val x y e A n) ≤
      mean (fun Q : Space P x y => countZ Q.val x y e A (n+1)) + 2*D/l)
    (ok : ∀ Q : Space P x y, ∀ d t, ∀ p ∈ F Q d t, Eligible Q.val x y e n (wit Q) d t p)
    (ctx : ∀ Q : Space P x y, FailWalk.within G (Q.val.failures x y e false A A (n+1)) (F Q))
    (fl : ∀ Q : Space P x y, Fails Q.val x y e false A A
      (Q.val.failures x y e false A A (n+1)) (wit Q)) :
    let z := mean (fun Q : Space P x y => countZ Q.val x y e A (n+1)/(D:ℝ))
    (1-68/A.card)*(mean (fun Q => FailWalk.testCount (F Q))/(D:ℝ)^3) ≤
      s*FailWalk.affine s z - mean (fun Q : Space P x y =>
        (Q.val.forcedSet false A (Q.val.failures x y e false A A (n+1)) (wit Q)).card/(D:ℝ))
        + 3*FailWalk.affine s z/A.card + 12*(4/l+4/(A.card:ℝ)+4/Real.sqrt D)+12/l +
          2*(mean (fun Q : Space P x y => restoreCount Q.val x y e n (wit Q) (F Q))/(D:ℝ)^3) := by
  intro z
  rw [add_assoc (_+3*_/_)]
  refine tests_assemble_extra crit ha hk hs hu ok ctx fl ?_
  rw [← add_assoc]
  exact cost_tilt blank ha hk os hs hu hl drop

theorem expected_marks_extra (crit : G.Critical D) (blank : P.Blank x y)
    (ha : A = P.missing x) (hk : 2 ≤ A.card) (os : (Aᶜ.card:ℝ) ≤ s*D)
    (hs : 0 ≤ s) (hu : s ≤ 1)
    (ok : ∀ Q : Space P x y, ∀ d t, ∀ p ∈ F Q d t, Eligible Q.val x y e n (wit Q) d t p)
    (ctx : ∀ Q : Space P x y, FailWalk.within G (Q.val.marks x y) (F Q))
    (fl : ∀ Q : Space P x y, Fails Q.val x y e false A A
      (Q.val.failures x y e false A A (n+1)) (wit Q)) :
    let z := A.card/(D:ℝ)
    (1-68/A.card)*(mean (fun Q => FailWalk.testCount (F Q))/(D:ℝ)^3) ≤
      s*FailWalk.affine s z - mean (fun Q : Space P x y =>
        (Q.val.forcedSet false A (Q.val.failures x y e false A A (n+1)) (wit Q)).card/(D:ℝ))
        + 3*FailWalk.affine s z/A.card +
          2*(mean (fun Q : Space P x y => restoreCount Q.val x y e n (wit Q) (F Q))/(D:ℝ)^3) :=
  marks_assemble_extra crit blank ha hk hs hu ok ctx fl (cost_marks blank ha hk os hs hu)

end
end V6.FailDraw
