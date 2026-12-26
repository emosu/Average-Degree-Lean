import V6.FSaving

/-! The net saving in the two ranges of the first failure calculation. -/
namespace V6.DCount.Saving
noncomputable section
set_option maxHeartbeats 2500000
variable {k n j D : ℕ} {d₀ R₀ B₀ I ε r N : ℝ}

def omega' (k n : ℕ) : ℝ := ((k:ℝ)-1)/((n:ℝ)-3)

theorem omega_le (hj : j=1 ∨ j=2) (eq : k=n+j) (hn : 11 ≤ n) :
    omega k n ≤ omega' k n := by
  have np : (11:ℝ) ≤ n := by exact_mod_cast hn
  have kp : (11:ℝ) ≤ k := by exact_mod_cast (by omega : 11 ≤ k)
  have b : (k:ℝ) ≤ n + (2:ℝ) := by exact_mod_cast (by omega : k ≤ n+2)
  have x : (k:ℝ)*(n-3) ≤ (n:ℝ)*(n-1) := by
    linarith only [mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ (n:ℝ)-3)]
  rw [omega,omega',div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left x (show 0 ≤ (k:ℝ)-1 by linarith)]

theorem sigma_lt (hn : 11 ≤ n) : sigma n < 1 := by
  have np : (11:ℝ) ≤ n := by exact_mod_cast hn
  have y : 0 < (n:ℝ)-1 := by linarith
  rw [sigma,div_lt_one (by positivity)]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr np)]

theorem f_upper (hD : 36 ≤ D) : f D ≤ 1-2/(D:ℝ) := by
  have dp : (36:ℝ) ≤ D := by exact_mod_cast hD
  have p : 0 < (D:ℝ) := by linarith
  have q : 0 ≤ 1-2/(D:ℝ) := sub_nonneg.mpr ((div_le_one p).mpr (by linarith))
  unfold f
  exact mul_le_of_le_one_right q (sub_le_self _ (by positivity))

theorem f_lower (D : ℕ) : 1-5/(D:ℝ) ≤ f D := by
  unfold f
  simp only [div_eq_mul_inv]
  nlinarith only [sq_nonneg ((D:ℝ)⁻¹)]

theorem direct_save (hj : j=1 ∨ j=2) (eq : k=n+j) (hn : 11 ≤ n)
    (hD : 36 ≤ D) (hd : 0 < d₀) (hp : 0 ≤ B₀) (hs : R₀ ≤ omega k n * B₀) :
    f D*R₀/d₀ ≤ omega' k n*f D*B₀/d₀ := by
  apply div_le_div_of_nonneg_right _ hd.le
  have w := hs.trans (mul_le_mul_of_nonneg_right (omega_le hj eq hn) hp)
  linarith only [mul_le_mul_of_nonneg_left w (f_nonneg hD)]

theorem joint_save (hj : j=1 ∨ j=2) (eq : k=n+j) (hn : 11 ≤ n)
    (hD : 36 ≤ D) (hd : 0 < d₀) (hu : d₀ ≤ 1)
    (hp : 0 ≤ B₀) (hs : R₀ ≤ omega k n * B₀) :
    f D*R₀/d₀ ≤ omega' k n*f D*B₀/d₀ +
      omega k n*(1-2/(D:ℝ))*B₀ - 2*omega k n*f D*B₀ + f D*R₀ := by
  have a := f_nonneg hD
  have op := omega_pos (show 11 ≤ k by omega) hn
  have reci : 0 ≤ 1/d₀-1 := sub_nonneg.mpr ((le_div_iff₀ hd).mpr (by linarith))
  have extra := mul_nonneg (mul_nonneg a reci) (sub_nonneg.mpr hs)
  have gain := mul_nonneg (mul_nonneg op.le hp) (sub_nonneg.mpr (f_upper hD))
  have first := direct_save (R₀ := omega k n * B₀) hj eq hn hD hd hp le_rfl
  simp only [div_eq_mul_inv] at extra gain first ⊢
  linarith only [extra,gain,first]

theorem net (hj : j=1 ∨ j=2) (eq : k=n+j) (hn : 17 ≤ n)
    (hD : 36 ≤ D) (hd : 0 < d₀) (hu : d₀ ≤ 1)
    (hp : 0 ≤ B₀) (hs : R₀ ≤ omega k n * B₀)
    (cost : N ≤ (I - omega' k n*f D*B₀/d₀) + ε +
      omega k n*(1-2/(D:ℝ))*(r-B₀) +
      (sigma n*N + 2*omega k n*f D*B₀ - f D*R₀)) :
    (1-sigma n)*N ≤ I+ε+omega k n*(1-2/(D:ℝ))*r - f D*R₀/d₀ := by
  have gain := joint_save hj eq (by omega) hD hd hu hp hs
  linarith only [gain,cost]

end
end V6.DCount.Saving
