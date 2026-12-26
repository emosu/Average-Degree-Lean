import V6.LowTailRows
import V6.LowCoef

/-! Lemma 3.5 after the combinatorial bounds on each terminal and
the global counts of the exceptional pairs. -/
namespace V6.LowTail
open Finset
noncomputable section
variable {α : Type} {T : Finset α} {D r d f : ℝ}
  {v N C E I S : α → ℝ}

theorem uniform_sum (hD : 0 < D) (hd : 2 ≤ d) (hr : 0 < r) (hs : r < 1/3)
    (he : r = d/D) (hf : f = D-d+1)
    (hN : ∑ t ∈ T, N t ≤ 5*f) (hCE : ∑ t ∈ T, (C t+E t) ≤ (d-2)*(f+1))
    (range : ∀ t ∈ T, LowCoef.Range r (v t))
    (n : ∀ t ∈ T, 0 ≤ N t) (k : ∀ t ∈ T, 0 ≤ C t) (e : ∀ t ∈ T, 0 ≤ E t)
    (sum : ∀ t ∈ T, S t ≤ LowCoef.V r (v t) ^ 2*N t + (1+LowCoef.tau D r (v t))*
      (LowCoef.U r (v t)*LowCoef.V r (v t)*I t +
        (LowCoef.U r (v t)*LowCoef.V r (v t)+LowCoef.eps r (v t))*C t))
    (bound : ∀ t ∈ T, I t ≤ E t + LowCoef.W D r (v t)*N t +
      (LowCoef.U r (v t)+LowCoef.tau D r (v t))*C t) :
    g₀ r + (∑ t ∈ T, 2*LowCoef.F r (v t)*S t)/(d*f) ≤ L r D := by
  refine uniform_rows hD hd hr hs he hf hN hCE range
    (fun t ht => add_nonneg (k t ht) (e t ht)) ?_
  intro t ht
  exact LowCoef.uniform_point (range t ht) hD (n t ht) (k t ht) (e t ht) (sum t ht) (bound t ht)

theorem large_sum (hD : 0 < D) (hd : 2 ≤ d) (hr : 0 < r) (hs : r < 1/3)
    (he : r = d/D) (hf : f = D-d+1)
    (hN : ∑ t ∈ T, N t ≤ 5*f)
    (hCI : ∑ t ∈ T, (C t+I t) ≤ (d-2)*f+500*(d-2)*Real.sqrt f)
    (range : ∀ t ∈ T, LowCoef.Range r (v t))
    (n : ∀ t ∈ T, 0 ≤ N t) (k : ∀ t ∈ T, 0 ≤ C t) (i : ∀ t ∈ T, 0 ≤ I t)
    (sum : ∀ t ∈ T, S t ≤ LowCoef.V r (v t) ^ 2*N t + (1+LowCoef.tau D r (v t))*
      (LowCoef.U r (v t)*LowCoef.V r (v t)*I t +
        (LowCoef.U r (v t)*LowCoef.V r (v t)+LowCoef.eps r (v t))*C t)) :
    g₀ r + (∑ t ∈ T, 2*LowCoef.F r (v t)*S t)/(d*f) ≤ Lstar r + 1600/Real.sqrt D := by
  refine large_rows hD hd hr hs he hf hN hCI ?_
  intro t ht
  exact LowCoef.large_point (range t ht) hD (n t ht) (k t ht) (i t ht) (sum t ht)

end
end V6.LowTail
