import V6.Parameters
import V6.Graph

namespace V6.Weights
noncomputable section

/-- The numerator defining the failure contribution is exactly the
expression (as:failuregain), with β₀=2a/v. -/
theorem tail_phi (s u v q : ℝ) (hv : 0 < v) :
    Φ s u v q = 4*v*(1-q) - v^2*(s*(1+(u+1+c s)*(1-q)) +
      max (2*(2/15)/v) (1/4) * (s-q)) := by
  have h : bv v = v^2 * max (2*(2/15)/v) (1/4) := by
    unfold bv
    rw [mul_max_of_nonneg _ _ (sq_nonneg v)]
    congr 1 <;> field_simp
    ring
  unfold Φ
  rw [h]
  ring

/-- The slope condition (as:sign) in monotonicity form. -/
theorem sign_condition (M m : ℕ) (s : ℝ) (hm : 13 ≤ m) (hs : 0 ≤ s) (hh : s ≤ 1) :
    let w := choose M m s
    Antitone (fun q : ℝ => (if m ≤ M then Φf (tOf m) q else Φ s (u s) w.v q) + 2*w.j*q) := by
  obtain ⟨_,_,_,_,_,_,hfixed,htail⟩ := valid M m s hm hs hh
  intro w' a b hab
  by_cases h : m ≤ M
  · have ht : 2*w'.j ≤ U (tOf m) := by
      change 2*(choose M m s).j ≤ U (tOf m)
      rw [(hfixed h).2.1]
      exact (hfixed h).2.2.1
    simp only [if_pos h, Φf]
    linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hab)]
  · have ht := (htail (Nat.lt_of_not_ge h)).2.2.2.2.2.2.2
    simp only [if_neg h, Φ]
    linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hab)]

end
end V6.Weights

namespace V6.Graph
open V6.Weights
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V}

/-- Lemma 6.6 on a critical graph. No walk estimates are assumptions. -/
theorem Critical.lemma_6_6 (h : G.Critical D) (hD : 20 ≤ D)
    (M : ℕ) (hM : 12 ≤ M) (hcut : 3*M ≤ 2*D) :
    C < 5 ∧ ∀ x : V,
      let s := (G.deg x : ℝ) / D
      let m := G.p D x
      (13 ≤ m → Valid M m s) ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ s →
        (m:ℝ) + W m ^ 2 + Dc m ^ 2 ≤ C + S D M m s q := by
  refine ⟨parameter_bound.1,?_⟩
  intro x
  have hd : (20:ℝ) ≤ D := by exact_mod_cast hD
  have hp : 0 < (D:ℝ) := by linarith
  have hc : (3:ℝ)*M ≤ 2*D := by exact_mod_cast hcut
  have hx : (G.deg x : ℝ) ≤ D := by exact_mod_cast h.cap x
  have he : (G.p D x : ℝ) = (D:ℝ)*(1-(G.deg x : ℝ)/D) := by
    unfold p
    rw [Nat.cast_sub (h.cap x), mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
  have H := parameter_bound.2.2.2 D M (G.p D x) ((G.deg x : ℝ)/D) hd hM
    (by linarith) he (div_nonneg (Nat.cast_nonneg _) hp.le) ((div_le_one hp).mpr hx)
  exact ⟨H.1,fun q hq hq' => (H.2 q hq hq').1⟩

end V6.Graph
