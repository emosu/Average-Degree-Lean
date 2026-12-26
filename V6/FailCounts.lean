import V6.FailInputs
import V6.PostBound
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {l : V → ℝ} {B : ℝ}
open Row Row.Retain
variable {β : Fin D} {U : Finset (Fin D)}

open Loss
set_option maxHeartbeats 1800000

theorem count_Z (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hx : 12 ≤ G.p D x) :
    let k := (P.missing x).card
    testZ P x y e (chosen P x y e) ≤ FiniteCost 2 k D (k-2) 1
       (1 - destRate P x y e) (G.deg x) - Saving.f D * rateZ P x y e / 1 := by
  intro k
  have hk : 13 ≤ k := by dsimp [k]; rw [root_size h f]; omega
  have r := nstar_bound (j := 2) (n := k-2) (k := k) (d₀ := 1)
    (b₀ := 1 - destRate P x y e) h f he hd rfl (.inr rfl) (by omega) (by omega)
    (by norm_num) le_rfl (fun Q => Z Q.val x y e) (chosen P x y e)
    (fun Q z => edgeLabel Q.val y z e) (mean_Z f e (by omega)) (cap_Z f e) (choices_Z f he)
  rw [one_mul] at r
  exact r

theorem count_M (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hx : 12 ≤ G.p D x) :
    let k := (P.missing x).card
    let H := (k:ℝ)/D
    testM P x y e ≤ FiniteCost 1 k D (k-1) H 1 (G.deg x) -
      Saving.f D * rateM P x y e / H := by
  intro k H
  have hk : 13 ≤ k := by dsimp [k]; rw [root_size h f]; omega
  have dp : 0 < D := by omega
  have kp : 0 < k := by omega
  have hu : H ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < D)).mpr
    rw [one_mul]
    exact Nat.cast_le.mpr ((card_le_univ _).trans (le_of_eq (Fintype.card_fin D)))
  have r := nstar_bound (j := 1) (n := k-1) (k := k) (d₀ := H) (b₀ := 1)
    h f he hd rfl (.inl rfl) (by omega) (by omega) (by dsimp [H]; positivity) hu
    (fun Q => Q.val.marks x y) (fun _ _ => ∅) (fun Q z => edgeLabel Q.val y z e)
    (mean_M f dp) (fun Q => (cap_M f dp Q).le) (choices_M f he)
  have e₀ : H * (D:ℝ)^3 = (k:ℝ)*(D:ℝ)^2 := by
    dsimp [H]
    field_simp
    ring
  rw [e₀] at r
  exact r

end
end V6.DCount.Initial
