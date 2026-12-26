import V6.Theorem1
import V6.Lemma65

/-! The low-degree part of the asymptotic estimate. Both the discrepancy
in the number of marks and the finite square error will be summed
against the actual deficiency. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset DCount LowSquare Loss Uni Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z : V} {π : V → V → Color V D} {ε δ : ℝ}

theorem sum_deficit (h : G.Critical D) :
    (∑ x, (G.p D x:ℝ)) ≤ 12*Fintype.card V := by
  have b := (h.average_iff (23/2)).mp h.theorem_1.2
  rw [Nat.cast_sum] at b
  linarith only [b,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

theorem W_floor (m : ℕ) : 2-2*(m:ℝ) ≤ Weights.W m := by
  unfold Weights.W Weights.ψ
  split
  · next h => rw [h]; norm_num
  split
  · linarith only [min_le_left (2/15*(m:ℝ)) (5/4),Nat.cast_nonneg (α:=ℝ) m]
  · next h =>
      have u : 12 < (m:ℝ) := by exact_mod_cast (lt_of_not_ge h)
      linarith

theorem Z_floor {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1/3) : -2 ≤ Weights.Z₀ s := by
  have js : Weights.J₀ s ≤ 2 := by
    unfold Weights.J₀
    linarith only [ht,mul_le_mul ht ht hs (by norm_num : (0:ℝ) ≤ 1/3)]
  have la : Weights.Lstar s ≤ 7/2 := by
    unfold Weights.Lstar
    have m : max (1-6*s) 0 ≤ 1 := max_le (by linarith) zero_le_one
    linarith
  unfold Weights.Z₀
  linarith only [js,la]

theorem g_le_one (h : G.Critical D) (low : 3*G.deg x < D) : g G D x ≤ 1 := by
  have a : (G.deg x:ℝ)/D ≤ 1/3 := low_share h low
  unfold g
  rw [div_le_iff₀ (by linarith : 0 < 1-(G.deg x:ℝ)/D)]
  linarith only [show 0 ≤ (G.deg x:ℝ)/D by positivity]

theorem mark_approx (h : G.Critical D) (low : 3*G.deg x < D) {a : ℝ} (ha : 0 ≤ a) :
    max ((D:ℝ)-3*G.deg x) 0 * Weights.Z₀ (s G D x) ≤
      f G D x * g G D x * (Weights.Z₀ (s G D x) - a) +
        (2*a + 3/(D:ℝ)) * (G.p D x:ℝ) := by
  have gp := g_nonneg h low
  have go := g_le_one h low
  have zp := Z_floor (s:=s G D x) (by unfold s; positivity) (low_share h low)
  have gc := mul_le_mul_of_nonneg_left zp gp
  have lo : 3*(G.deg x:ℝ) < D := by exact_mod_cast low
  have dp : (0:ℝ) < D := by exact_mod_cast ((h.deg_pos x).trans_le (h.cap x))
  have p : (G.p D x:ℝ) = (D:ℝ)-G.deg x := Nat.cast_sub (h.cap x)
  have one : (1:ℝ) ≤ G.deg x := by exact_mod_cast h.deg_pos x
  have cap : f G D x * g G D x ≤ 2*(G.p D x:ℝ) := by
    rw [mark_weight h low]
    linarith only [p,go,one]
  have er : 2 ≤ 3/(D:ℝ) * (G.p D x:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ dp]
    linarith only [lo,p]
  have w := mul_le_mul_of_nonneg_right cap ha
  rw [max_eq_left (sub_nonneg.mpr lo.le),mark_weight h low]
  rw [mark_weight h low] at w
  linarith only [w,er,gc,go]

end
end V6.Asym