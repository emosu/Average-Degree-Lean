import V6.FSavingPoint

/-! Terminal multiplicities and the saving for every supported color in S.
The inequalities are pointwise in the given coloring. -/
namespace V6.DCount.Saving
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D k n j : ℕ} {P : Color V D} {x t : V}
    {e c : Fin D} {S : Finset V} {d₀ : ℝ} {w : Fin D → V → ℝ}

theorem f_scaled (hD : 36 ≤ D) : (D:ℝ)^2*f D = ((D:ℝ)-2)*(D-3) := by
  have z : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have a (t : ℝ) : (D:ℝ)*(1-t/D) = D-t := by rw [mul_sub,mul_one,mul_div_cancel₀ _ z.ne']
  rw [f,← a 2,← a 3]
  ring

theorem f_nonneg (hD : 36 ≤ D) : 0 ≤ f D := by
  have d : (36:ℝ) ≤ D := by exact_mod_cast hD
  have a : 0 < (D:ℝ)^2 := pow_pos (by linarith) _
  apply nonneg_of_mul_nonneg_right _ a
  rw [f_scaled hD]
  exact mul_nonneg (by linarith) (by linarith)

theorem limit_weight (hD : 36 ≤ D) (hd : 0 < d₀) :
    d₀ * D * ((D:ℝ)-12) ≤ d₀ * (D:ℝ)^2 * f D := by
  rw [mul_assoc,mul_assoc,f_scaled hD]
  apply mul_le_mul_of_nonneg_left _ hd.le
  linarith only [Nat.cast_nonneg (α := ℝ) D]

private theorem charge {m l z σ b : ℝ} (lo : 0 ≤ m) (hi : m ≤ b)
    (upper : l ≤ σ + z) (hz : 0 ≤ z) :
    m*l ≤ σ*m + b*z := by
  have u := mul_le_mul_of_nonneg_left upper lo
  have t := mul_le_mul_of_nonneg_right hi hz
  linarith only [u,t]

theorem color_bound (size : (P.missing x).card = k) (hj : j=1 ∨ j=2)
    (eq : k=n+j) (hn : 17 ≤ n) (e : Fin D) (S : Finset V)
    (hD : 36 ≤ D) (hd : 0 < d₀) (c : Fin D)
    (lo : ∀ t, 0 ≤ w c t) (hi : ∀ t, w c t ≤ d₀ * D * ((D:ℝ)-12)) :
    (∑ t, w c t * loss n (N P x c t)) ≤ sigma n * (∑ t, w c t) +
      2*omega k n*(d₀*(D:ℝ)^2*f D)*(∑ t, pair k (N P x c t)) -
      (if c ∈ R P x e S n then d₀*(D:ℝ)^2*f D else 0) := by
  let b := d₀*(D:ℝ)^2*f D
  have hk : 11 ≤ k := by omega
  have nn : 11 ≤ n := by omega
  have cap (t) : w c t ≤ b := (hi t).trans (limit_weight hD hd)
  have p (t) := mul_nonneg (omega_pos hk nn).le (pair_nonneg hk (N P x c t))
  by_cases hc : c ∈ R P x e S n
  · have par (t) : w c t*loss n (N P x c t) ≤ sigma n*w c t + b*omega k n*pair k (N P x c t) := by
      rw [mul_assoc b]
      exact charge (lo t) (cap t) (exceptional hk hn (unique_class size hj eq hc t)) (p t)
    have s := sum_le_sum (s := univ) fun t _ => par t
    rw [sum_add_distrib,← mul_sum,← mul_sum] at s
    have bp : 0 ≤ b := mul_nonneg (mul_nonneg hd.le (sq_nonneg _)) (f_nonneg hD)
    have u := mul_le_mul_of_nonneg_left (unit_pair hk nn hc) bp
    rw [if_pos hc]
    unfold b at s u
    linarith only [u,s]
  · have par (t) : w c t*loss n (N P x c t) ≤ sigma n*w c t +
          2*omega k n*b*pair k (N P x c t) := by
      rw [show 2*omega k n*b*pair k (N P x c t) =
        b*(2*(omega k n*pair k (N P x c t))) by ring]
      exact charge (lo t) (cap t) (ordinary hk nn _)
        (mul_nonneg (by norm_num) (p t))
    have s := sum_le_sum (s := univ) fun t _ => par t
    rw [sum_add_distrib,← mul_sum,← mul_sum] at s
    rw [if_neg hc,sub_zero]
    exact s

theorem first_loss (size : (P.missing x).card = k) (hj : j=1 ∨ j=2)
    (eq : k=n+j) (hn : 17 ≤ n) (e : Fin D) (S : Finset V)
    (hD : 36 ≤ D) (hd : 0 < d₀) (w : Fin D → V → ℝ)
    (lo : ∀ c ∈ P.outside x e, ∀ t, 0 ≤ w c t)
    (hi : ∀ c ∈ P.outside x e, ∀ t, w c t ≤ d₀ * D * ((D:ℝ)-12)) :
    (∑ c ∈ P.outside x e, ∑ t, w c t * loss n (N P x c t)) / (d₀ * (D:ℝ)^3) ≤
      sigma n * (∑ c ∈ P.outside x e, ∑ t, w c t) / (d₀ * (D:ℝ)^3) +
      2*omega k n*f D*B P x e k - f D*(R P x e S n).card / D := by
  have dp : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have den : 0 < d₀ * (D:ℝ)^3 := by positivity
  have s := sum_le_sum (s := P.outside x e) fun c hc =>
    color_bound (w := w) size hj eq hn e S hD hd c (lo c hc) (hi c hc)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_ite_mem] at s
  have sub : R P x e S n ⊆ P.outside x e := filter_subset _ _
  rw [inter_eq_right.mpr sub,sum_const,nsmul_eq_mul] at s
  refine (div_le_div_of_nonneg_right s den.le).trans ?_
  rw [sub_div,add_div]
  apply le_of_eq
  unfold B
  apply congrArg₂ (fun a b : ℝ => a - b)
  · apply congrArg₂ (fun a b : ℝ => a + b) rfl
    field_simp
    ring
  · field_simp
    ring

end
end V6.DCount.Saving
