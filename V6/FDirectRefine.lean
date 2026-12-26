import V6.FDirectCosts

/-! Recombine the actual restricted tests with both kinds of savings.
All summations here are in the original coloring. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x y z t : V}
    {a e g d i j c : Fin D} {A O F : Finset (Fin D)}

theorem triples_refined (hA : n ≤ (choices P x F a e).card) (hn : 11 ≤ n) :
    let A := choices P x F a e
    let O := P.outside x e
    ((Initial.triples P x y z F a e).card:ℝ) ≤
      firstSum A O (firstPart P x y z F a e n) +
      Saving.omega (P.missing x).card n * secondSum P x A O +
      (F1 n*(P.missing x).card*(O.card:ℝ) + F2 n*(O.card:ℝ)*(O.card-1)) +
      lateCost P x z e A O := by
  let A := choices P x F a e
  let O := P.outside x e
  let u (g d) := ((targets P x y z F a e g d).card:ℝ)
  let L (g d i j) := ((lateSet P x z e g d i j).card:ℝ)
  let w := firstPart P x y z F a e n
  let ω := Saving.omega (P.missing x).card n
  have sub : A ⊆ P.missing x := sdiff_subset
  have out {i} (h : i ∈ O) : i ∉ P.missing x := mt mem_missing.mp (mem_filter.mp h).2.1
  have ii (g) (hg : g ∈ A) (d) (hd : d ∈ A.erase g) : u g d ≤ L g d g d :=
    targets_ii hg (mem_erase.mp hd).2
  have mixed (c) (hc : c ∈ O) (i) (hi : i ∈ A) :
      u i c + u c i ≤ w i c + ω*single P x c i + F1 n +
      ((∑ j ∈ A.erase i, L i c i j) / ((A.card:ℝ)-3) +
       (∑ j ∈ A.erase i, L c i i j) / ((A.card:ℝ)-1)) := by
    have io := (targets_io' (y:=y) (z:=z) hi (out hc) hA hn).trans
      (add_le_add (add_le_add (first_mixed sub hA hn hi (out hc) _) le_rfl) le_rfl)
    have oi := (targets_oi (y:=y) (z:=z) (out hc) hi hA hn).trans
      (add_le_add (add_le_add (single_ratio sub hA hn (out hc) hi) le_rfl) le_rfl)
    refine (add_le_add io oi).trans ?_
    unfold w firstPart ω L F1 A
    exact le_of_eq (by ring)
  have outer (g) (hg : g ∈ O) (d) (hd : d ∈ O.erase g) :
      u g d ≤ w g d + ω*double P x g d + F2 n +
      (∑ i ∈ A, ∑ j ∈ A.erase i, L g d i j) / ((A.card:ℝ)*(A.card-1)) := by
    have dx := out (mem_erase.mp hd).2
    exact (targets_oo' (y:=y) (z:=z) (out hg) dx hA hn).trans
      (add_le_add (add_le_add (first_outer sub hA hn (out hg) dx _) le_rfl) le_rfl)
  have a₁ := sum_le_sum (s:=A) fun g hg => sum_le_sum (ii g hg)
  have a₂ := sum_le_sum (s:=O) fun c hc => sum_le_sum (mixed c hc)
  have a₃ := sum_le_sum (s:=O) fun g hg => sum_le_sum (outer g hg)
  simp only [sum_add_distrib,← mul_sum] at a₂ a₃
  have a₄ := extra_mixed sub O hn
  rw [extra_outer O (F2 n)] at a₃
  dsimp only
  rw [triples_reindex]
  change allRows A O u ≤ firstSum A O w + ω*secondSum P x A O +
    (F1 n*(P.missing x).card*(O.card:ℝ) + F2 n*(O.card:ℝ)*(O.card-1)) + lateCost P x z e A O
  unfold allRows firstSum secondSum lateCost
  simp only [sum_add_distrib]
  unfold L at a₁ a₂ a₃
  linarith only [a₁,a₂,a₃,a₄]

end
end V6.DCount.Dispatch
