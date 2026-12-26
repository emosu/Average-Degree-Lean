import V6.FailCostCollect
import V6.FailCostTiltVariation

/-! Section 8, the sum of both weighted later stages in the unbounded
range. We evaluate the weights at the sweep inputs, then account for
all changes of coloring by the single chosen-level estimate. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

open FailWalk
open Persist (countZ)

theorem cost_tilt {s : ℝ} (blank : P.Blank x y) (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (os : (Aᶜ.card:ℝ) ≤ s*D) (hs : 0 ≤ s) (hu : s ≤ 1) (hl : 0 < l)
    (drop : mean (fun Q : Space P x y => countZ Q.val x y e A n) ≤
      mean (fun Q : Space P x y => countZ Q.val x y e A (n+1)) + 2*D/l) :
    let Z := fun Q : Color V D => countZ Q x y e A (n+1)/(D:ℝ)
    mean (fun Q : Space P x y =>
      costs Q.val x A (fun C => tilt s (Z C)) (fun C => countZ C x y e A n)) ≤
    mean (fun Q : Space P x y =>
      affine s (Z Q.val)*(s-C (Q.val.pathRecord x A)/D)) +
      12*(4/l+4/(A.card:ℝ)+4/Real.sqrt D)+12/l := by
  intro Z
  let U := fun Q : Color V D => countZ Q x y e A n
  let W := fun Q : Color V D => countZ Q x y e A (n+1)
  let θ := fun Q => tilt s (Z Q)
  have cap := (card_le_univ A).trans (Fintype.card_fin D).le
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have zp (Q) : 0 ≤ Z Q := div_nonneg (Nat.cast_nonneg _) dp.le
  have tp (Q) : 0 ≤ θ Q ∧ θ Q ≤ 1 := ⟨tilt_nonneg hs (zp Q),tilt_le_one hs (zp Q)⟩
  have up (Q) : 0 ≤ U Q ∧ U Q ≤ D :=
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Persist.failure_cap _ _ _ _ _ _ _ _)⟩
  refine (cost_mean blank ha hk tp up).trans ?_
  refine collect_costs (Ω:=Space P x y) dp (fun Q => U Q.val) (fun Q => W Q.val)
    (fun Q => variation Q.val x A U) (fun Q => variation Q.val x A θ)
    _ _ drop (prev_variation blank ha hk hl drop) (tilt_variation blank ha hk hs hl drop) ?_
  intro Q
  have cp : 0 ≤ C (Q.val.pathRecord x A) := by
    rw [C_sum]
    have m : 2 ≤ Fintype.card A := by rwa [Fintype.card_coe]
    refine sum_nonneg fun c _ => ?_
    rw [← pairMean_unif m 0]
    exact pairMean_mono m fun i j _ => linked_nonneg _ _ _
  have le : W Q.val ≤ U Q.val :=
    Nat.cast_le.mpr (card_le_card (Persist.monotone _ _ _ _ _ _ _ _))
  exact add_costs dp (tilt_main dp os (sub_nonneg.mp (outside_nonneg hk Q.val x)) cp hs hu
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) le)

end
end V6.FailDraw
