import V6.FailFixedRate
import V6.FailPairTable
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]
variable {G : Graph V} {S : Finset V} {R : Fin D → V → Finset (V × V)}
open DCount Persist
variable {e : Fin D} {l n : ℕ}
  {F : Space P x y → Fin D → V → Finset (V × V)}
  {wit : Space P x y → V → Finset (Fin D)}
  {α : ℝ}

def param (I : Finset (Fin D)) := 1/((I.card:ℝ)-1)

theorem fixed_tests (crit : G.Critical D) (frame : Graph.Chain.Frame G P x y)
    (ha : A = P.missing x) (sub : I ⊆ A) (hm : 11 ≤ I.card)
    (drop : mean (fun q : Space P x y => prev q.val x y e A I n) ≤
      mean (fun q : Space P x y => prev q.val x y e A I (n+1)) + 2*D/l)
    (fw : ∀ q : Space P x y, Fails q.val x y e true A I (fixedZ q.val x y e A I n) (wit q))
    (withinR : ∀ q, within G (fixedZ q.val x y e A I n) (F q))
    (ok : ∀ q d t, ∀ p ∈ F q d t, Allowed q.val x I d t p)
    (pr : ∀ q, Prefix q.val x y e A I n (F q)) :
    let t := param I
    Weights.R₀ t * mean (fun q => testCount (F q) / (D:ℝ)^3) ≤
      (2-Weights.ω t) * μ P x y e A I n + Weights.B t -
      Weights.B t * forced P x y e A I n wit + 2/(l:ℝ) := by
  intro t
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((crit.deg_pos x).trans_le (crit.cap x))
  have mp : 11 ≤ (I.card:ℝ) := by exact_mod_cast hm
  have ht := Weights.pair_tests _ mp
  have h₂ : 2 ≤ I.card := by omega
  have tb := table_mean frame.B ha sub hm F pr
  have rw' := row_mean frame.B ha sub h₂ F
  refine fixed_average _ (fun q : Space P x y => prev q.val x y e A I (n+1)/D)
    (fun q => prev q.val x y e A I n/D)
    (fun q => C (restrictedRecord q.val x A I)/D)
    (fun q => ((q.val.forcedSet true A (fixedZ q.val x y e A I n) (wit q)).card:ℝ)/D)
    (fun q => 2*((penultimate q.val x A I).card/(D:ℝ))/I.card)
    _ _ (b_nonneg mp ht) ?_ rw' tb ?_ ?_ ?_
  · intro q
    exact fixed_count crit (withinR q) (fw q) hm (failure_cap _ _ _ _ _ _ _ _) (ok q)
  · exact fun q => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (monotone _ _ _ _ _ _ _ _))) dp.le
  · exact fun q => div_nonneg (link_nonneg h₂ _ _ _) dp.le
  · rw [mean_div,mean_div]
    refine (div_le_div_of_nonneg_right drop dp.le).trans_eq ?_
    rw [add_div,div_right_comm (2*(D:ℝ)),mul_div_cancel_right₀ _ dp.ne']

end
end V6.FailWalk