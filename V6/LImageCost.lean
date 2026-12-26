import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Passing from the small and large image counts to the normalized
square-root estimate in Lemma 3.5. -/
namespace V6.LCount
noncomputable section

variable {m b f n S U : ℕ}

theorem image_count (hf : 0 < f) (h : n = Nat.sqrt f)
    (u : f*S ≤ 6*(n+3)*(m*b*(f+1))) (q : n*U ≤ (m*(5*f))*b) :
    m*b*(f+1)+S+U ≤ m*b*f + 69*n*(m*b) := by
  have hn : 0 < n := h.symm ▸ Nat.sqrt_pos.mpr hf
  have s : S ≤ 48*n*(m*b) := by
    apply le_of_mul_le_mul_left _ hf
    have a : n+3 ≤ 4*n := by omega
    have r : f+1 ≤ 2*f := by omega
    calc
      _ ≤ 6*(n+3)*(m*b*(f+1)) := u
      _ ≤ 6*(4*n)*(m*b*(2*f)) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ r)
      _ = _ := by ring
  have t : U ≤ 20*n*(m*b) := by
    apply le_of_mul_le_mul_left _ hn
    have a : n+1 ≤ 2*n := by omega
    have r : f ≤ (2*n)*(2*n) :=
      (Nat.eq_sqrt.mp h).2.le.trans (Nat.mul_le_mul a a)
    calc
      _ ≤ m*(5*f)*b := q
      _ ≤ m*(5*((2*n)*(2*n)))*b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r))
      _ = _ := by ring
  have st := Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left (m*b) (show f+1 ≤ f+n by omega)) s) t
  exact st.trans (le_of_eq (by ring))

theorem image_cost {m b f n S U : ℕ} (hm : 0 < m) (hf : 24 ≤ f) (h : n = Nat.sqrt f)
    (u : f*S ≤ 6*(n+3)*(m*b*(f+1))) (q : n*U ≤ (m*(5*f))*b) :
    ((m*b*(f+1)+S+U : ℕ):ℝ)/m ≤ (b:ℝ)*f + 500*b*Real.sqrt (f:ℝ) := by
  have pn : (n:ℝ) ≤ Real.sqrt (f:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.eq_sqrt'.mp h).1
  have k : (69:ℝ)*n ≤ 500*Real.sqrt (f:ℝ) :=
    mul_le_mul (by norm_num) pn (Nat.cast_nonneg n) (by norm_num)
  have z := Nat.cast_le (α := ℝ) |>.mpr (image_count (by omega) h u q)
  rw [div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)<m)]
  refine z.trans ?_
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right k
    (show 0 ≤ (m:ℝ)*b by positivity))).trans (le_of_eq (by ring))

end
end V6.LCount
