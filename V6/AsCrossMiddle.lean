import V6.AsCrossRow
import V6.JointDropBase

/-! The remaining part of the endpoint square. The last summand keeps
the per-root error in replacing the individual survival probabilities. -/
namespace V6.Asym
open Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x t : V}


variable {m : V → V → ℝ} {τ : V → V → V → ℝ} {q e : V → ℝ}

theorem middle_average (M : ℕ) (h : G.Critical D)
    (mp : ∀ x ∈ roots G D, ∀ y, 0 ≤ m x y)
    (ms : ∀ y, (∑ x ∈ roots G D, m x y) ≤ T G D (ell G D) y)
    (pr : ∀ x ∈ roots G D, ∀ y t, 0 ≤ τ x y t ∧ τ x y t ≤ 1) :
    (∑ t, (E G D M (survivor G D m τ) t/2 + Q G D t)^2) ≤
      (11/40)^2 * (∑ y, (T G D (R G D) y)^2) +
      ∑ x ∈ roots G D, ∑ y, middleTerm G D M m x y * T G D (τ x y) y := by
  have b := sum_le_sum (s:=univ) fun t _ =>
    T_square h (fun y => innerRow G D M m τ y t) t
  rw [T_flip G D (fun y t => innerRow G D M m τ y t ^ 2)] at b
  simp_rw [row_eq]
  refine b.trans ?_
  rw [sum_comm (s:=roots G D),mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have row (t : V) : innerRow G D M m τ y t ^ 2 ≤
      (11/40)^2 * (T G D (R G D) y)^2 +
        ∑ x ∈ roots G D, middleTerm G D M m x y * τ x y t :=
    middle_row _ (j G D M) (fun x => m x y) (fun x => τ x y t)
      (T G D (R G D) y) _ (fun x hx => mp x hx y) (ms y) (fun x hx => pr x hx y t)
  refine (T_mono G D row y).trans ?_
  rw [T_constant_sum G D (roots G D) (fun x => τ x y) (fun x => middleTerm G D M m x y)]
  refine add_le_add ?_ le_rfl
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((h.deg_pos y).trans_le (h.cap y))
  rw [div_le_iff₀ dp, mul_comm (G.deg y:ℝ)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.cap y)) (by positivity)

theorem total_le_L₀ (hd : 20 ≤ D) (G : Graph V) (y : V) :
    T G D (ell G D) y + T G D (R G D) y ≤ T G D (Joint.L₀ G D) y := by
  rw [add_comm,← T_add]
  apply T_mono
  intro t
  obtain ⟨_,a,b⟩ := FailWalk.load_bounds hd G t
  exact le_min (a.trans (FailWalk.Batch.ref_le G D t)) (b.trans_eq (by ring))

theorem middle_term_cap (M : ℕ) (h : G.Critical D) (hd : 20 ≤ D)
    (hx : x ∈ roots G D) (y : V) (mp : 0 ≤ m x y) :
    0 ≤ middleTerm G D M m x y ∧ middleTerm G D M m x y ≤ m x y * T G D (Joint.L₀ G D) y := by
  have jp := (ranges h hx M).2.2.1
  have ju := (ranges h hx M).2.2.2.1
  unfold Weights.vf at ju
  have lp : 0 ≤ T G D (ell G D) y := div_nonneg
    (sum_nonneg fun _ _ => ell_nonneg hd G _) (Nat.cast_nonneg _)
  have rp : 0 ≤ T G D (R G D) y := div_nonneg
    (sum_nonneg fun _ _ => R_nonneg G D _) (Nat.cast_nonneg _)
  unfold middleTerm
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (le_trans ?_ (total_le_L₀ hd G y)) mp⟩
  exact add_le_add (mul_le_of_le_one_left lp (by nlinarith)) (mul_le_of_le_one_left rp (by linarith))

theorem middle (M : ℕ) (h : G.Critical D) (hd : 20 ≤ D)
    (mp : ∀ x ∈ roots G D, ∀ y, 0 ≤ m x y)
    (ms : ∀ y, (∑ x ∈ roots G D, m x y) ≤ T G D (ell G D) y)
    (pr : ∀ x ∈ roots G D, ∀ y t, 0 ≤ τ x y t ∧ τ x y t ≤ 1)
    (size : ∀ x ∈ roots G D, ∀ y, T G D (τ x y) y ≤ q x + e x)
    (ep : ∀ x ∈ roots G D, 0 ≤ e x) :
    (∑ t, (E G D M (survivor G D m τ) t / 2 + Q G D t)^2) ≤
      (11/40)^2 * (∑ y, (T G D (R G D) y)^2) +
      ∑ x ∈ roots G D, ((∑ y, m x y * (j G D M x^2/4*q x*T G D (ell G D) y +
        11/40*j G D M x*q x*T G D (R G D) y)) + e x * (∑ y, m x y * T G D (Joint.L₀ G D) y)) := by
  refine (middle_average M h mp ms pr).trans (add_le_add le_rfl (sum_le_sum fun x hx => ?_))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  obtain ⟨p,b⟩ := middle_term_cap M h hd hx y (mp x hx y)
  have w := mul_le_mul_of_nonneg_left (size x hx y) p
  have u := mul_le_mul_of_nonneg_left b (ep x hx)
  unfold middleTerm at w u ⊢
  linarith only [w,u]

end
end V6.Asym
