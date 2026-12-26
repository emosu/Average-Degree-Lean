import V6.FailDrawAssemble
import V6.FailCost
import V6.FailCostMain

/-! Expected test counts in the growing-palette case. -/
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


theorem expected_tests (crit : G.Critical D) (blank : P.Blank x y)
    (ha : A = P.missing x) (hk : 2 ≤ A.card) (os : (Aᶜ.card:ℝ) ≤ s*D)
    (hs : 0 ≤ s) (hu : s ≤ 1) (hl : 0 < l)
    (drop : mean (fun Q : Space P x y => countZ Q.val x y e A n) ≤
      mean (fun Q : Space P x y => countZ Q.val x y e A (n+1)) + 2*D/l)
    (ok : ∀ Q : Space P x y, ∀ d t, ∀ p ∈ F Q d t, Allowed Q.val x y e n d t p)
    (ctx : ∀ Q : Space P x y, FailWalk.within G (Q.val.failures x y e false A A (n+1)) (F Q))
    (fl : ∀ Q : Space P x y, Fails Q.val x y e false A A
      (Q.val.failures x y e false A A (n+1)) (wit Q)) :
    let z := mean (fun Q : Space P x y => countZ Q.val x y e A (n+1)/(D:ℝ))
    (1-68/A.card)*(mean (fun Q => FailWalk.testCount (F Q))/(D:ℝ)^3) ≤
      s*FailWalk.affine s z - mean (fun Q : Space P x y =>
        (Q.val.forcedSet false A (Q.val.failures x y e false A A (n+1)) (wit Q)).card/(D:ℝ))
        + 3*FailWalk.affine s z/A.card + 12*(4/l+4/(A.card:ℝ)+4/Real.sqrt D)+12/l := by
  intro z
  rw [add_assoc (_+3*_/_)]
  refine tests_assemble crit ha hk hs hu ok ctx fl ?_
  rw [← add_assoc]
  exact cost_tilt blank ha hk os hs hu hl drop

theorem expected_marks (crit : G.Critical D) (blank : P.Blank x y)
    (ha : A = P.missing x) (hk : 2 ≤ A.card) (os : (Aᶜ.card:ℝ) ≤ s*D)
    (hs : 0 ≤ s) (hu : s ≤ 1)
    (ok : ∀ Q : Space P x y, ∀ d t, ∀ p ∈ F Q d t, Allowed Q.val x y e n d t p)
    (ctx : ∀ Q : Space P x y, FailWalk.within G (Q.val.marks x y) (F Q))
    (fl : ∀ Q : Space P x y, Fails Q.val x y e false A A
      (Q.val.failures x y e false A A (n+1)) (wit Q)) :
    let z := A.card/(D:ℝ)
    (1-68/A.card)*(mean (fun Q => FailWalk.testCount (F Q))/(D:ℝ)^3) ≤
      s*FailWalk.affine s z - mean (fun Q : Space P x y =>
        (Q.val.forcedSet false A (Q.val.failures x y e false A A (n+1)) (wit Q)).card/(D:ℝ))
        + 3*FailWalk.affine s z/A.card :=
  marks_assemble crit blank ha hk hs hu ok ctx fl (cost_marks blank ha hk os hs hu)

end
end V6.FailDraw
