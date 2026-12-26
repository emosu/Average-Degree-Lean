import V6.FailCounts
import V6.FinalCost

/-! Lemma 4.3, both estimates from the hypotheses on the graph and weights. -/
namespace V6.DCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}

open Initial
set_option maxHeartbeats 2000000
theorem lemma_4_3 (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hx : 12 ≤ G.p D x)
    {α β : ℝ} (ha : α ≤ 2/3) (hb : 1/4 ≤ β) (hb' : β ≤ 1-5*(1/(D:ℝ)))
    (l : V → ℝ) (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ α*D-11)
    (cap : ∀ t, l t ≤ ((G.p D t - 11 : ℕ):ℝ)) :
    let s := (G.deg x:ℝ)/D
    let m := G.p D x
    let t := 1/(m:ℝ)
    let q := destRate P x y e
    failureCost G P x y e l β ≤
      Uniform.X m s t q α (Uniform.T₂ (m-1)) + β * (s-q-1/(D:ℝ)) ∧
    (s ≤ 1/3 → markCost G P x y (markWeight G D) ≤ Uniform.JM m s t) := by
  intro s m t q
  constructor
  · have u := expected_Z h hd f he hx (chosen_spec P x y e) ha hb pos ub cap
    have v := residual_Z h hd f e hx (chosen P x y e) hb' (count_Z h hd f he hx)
    exact u.trans (add_le_of_nonpos_right v)
  · intro hs
    have u := mark_reduction h hd f he hs
    have v := residual_M h hd f e hs (count_M h hd f he hx)
    exact u.trans (add_le_of_nonpos_right v)

theorem lemma_4_3_marks (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hs : (G.deg x:ℝ)/D ≤ 1/3) :
    markCost G P x y (markWeight G D) ≤
      Uniform.JM (G.p D x) ((G.deg x:ℝ)/D) (1/(G.p D x:ℝ)) := by
  have hx := low_size h hd hs
  exact (mark_reduction h hd f he hs).trans (add_le_of_nonpos_right
    (residual_M h hd f e hs (count_M h hd f he (by omega))))

theorem lemma_4_3_weights (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hx : 12 ≤ G.p D x) :
    let s := (G.deg x:ℝ)/D
    let m := G.p D x
    let t := 1/(m:ℝ)
    let q := destRate P x y e
    let b := (4/11)/Uniform.v s
    failureCost G P x y e (failureWeight G D x) b ≤
      Uniform.X m s t q (Uniform.cap s) (Uniform.T₂ (m-1)) + b * (s-q-1/(D:ℝ)) := by
  intro s m t q b
  obtain ⟨_,_,vp,_,_,_,lb,_⟩ := ((h.lemma_4_4 hd).2 x).1 hx
  have hb : b ≤ 1-5*(1/(D:ℝ)) := (div_le_iff₀ vp).mpr (by rw [mul_comm]; exact lb)
  exact (failure_reduction h hd f he hx).trans (add_le_of_nonpos_right
    (residual_Z h hd f e hx (chosen P x y e) hb (count_Z h hd f he hx)))

end
end V6.DCount
