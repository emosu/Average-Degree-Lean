import V6.FinalCostBase
import V6.InitialNumericUniform

/-! Homogeneous forms of the table constants, with t = 1/m. -/
namespace V6.DCount
noncomputable section
set_option maxHeartbeats 3000000
variable {j k D n d m : ℕ} {d₀ b₀ R₀ B₀ N : ℝ}

open Saving

theorem scaled_factors (k n : ℕ) (t : ℝ) (ht : t ≠ 0) :
    let K := (k:ℝ)*t
    let G := (n:ℝ)*t
    omega' k n = (K-t)/(G-3*t) ∧
    omega k n = K*(K-t)/(G*(G-t)) ∧
    sigma n = (G+2*t)^2/(8*(G-t)^2) ∧
    Escape.F1 n = 12*Uniform.T₁ n*t/(G-t)+2*t/(G-3*t) ∧
    Escape.F2 n = 6*Uniform.T₂ n*t/G + 6*Uniform.T₁ n*t/(G-t) := by
  dsimp only
  have nk : (k:ℝ)*t-t = ((k:ℝ)-1)*t := by ring
  have nn : (n:ℝ)*t-t = ((n:ℝ)-1)*t := by ring
  have np : (n:ℝ)*t+2*t = ((n:ℝ)+2)*t := by ring
  have nm : (n:ℝ)*t-3*t = ((n:ℝ)-3)*t := by ring
  rw [nk,nn,np,nm]
  refine ⟨(mul_div_mul_right _ _ ht).symm,?_,?_,?_,?_⟩
  · rw [mul_mul_mul_comm (k:ℝ) t,mul_mul_mul_comm (n:ℝ) t,
      mul_div_mul_right _ _ (mul_ne_zero ht ht)]
    rfl
  · rw [mul_pow,mul_pow,← mul_assoc (8:ℝ),mul_div_mul_right _ _ (pow_ne_zero _ ht)]
    rfl
  · rw [mul_div_mul_right _ _ ht,mul_div_mul_right _ _ ht]
    rfl
  · rw [mul_div_mul_right _ _ ht,mul_div_mul_right _ _ ht]
    rfl

theorem parameters (hd : 0 < D) (hm : 12 ≤ m) (sum : m+d=D) :
    let t := 1/(m:ℝ)
    let s := (d:ℝ)/D
    0 < t ∧ t ≤ 1/12 ∧ (1-s)*t = 1/(D:ℝ) ∧
    (1-s)*(1+t) = ((m+1:ℕ):ℝ)*(1/(D:ℝ)) ∧
    ((m+1:ℕ):ℝ)*t = 1+t ∧ (m:ℝ)*t = 1 ∧ ((m-1:ℕ):ℝ)*t = 1-t := by
  have mp : (12:ℝ) ≤ m := by exact_mod_cast hm
  have pm : (0:ℝ) < m := by linarith
  have pd : (0:ℝ) < D := Nat.cast_pos.mpr hd
  have eq : (m:ℝ) + d = D := by exact_mod_cast sum
  dsimp only
  have k : (m:ℝ)*(1/(m:ℝ)) = 1 := mul_one_div_cancel pm.ne'
  have base : 1-(d:ℝ)/D = (m:ℝ)/D := by field_simp; linarith
  rw [base,Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  refine ⟨by positivity,div_le_div_of_nonneg_left (by norm_num) (by norm_num) mp,
    ?_,?_,?_,k,?_⟩
  · field_simp
    ring
  · rw [mul_one_div]
    field_simp
    ring
  · rw [add_mul,k,one_mul]
  · rw [sub_mul,k,one_mul]

theorem f_rewrite (D : ℕ) :
    f D = (1-2*(1/(D:ℝ)))*(1-3*(1/(D:ℝ))) := by
  unfold f
  simp only [mul_one_div]

theorem Z_factors (hm : 12 ≤ m) :
    let t := 1/(m:ℝ)
    let n := m - 1
    omega' (m+1) n = 1/(1-4*t) ∧
    omega (m+1) n = (1+t)/((1-t)*(1-2*t)) ∧
    sigma n = (1+t)^2/(8*(1-2*t)^2) ∧
    Escape.F1 n = 12*Uniform.T₁ n*t/(1-2*t)+2*t/(1-4*t) ∧
    Escape.F2 n = 6*Uniform.T₂ n*t/(1-t) + 6*Uniform.T₁ n*t/(1-2*t) := by
  let t := 1/(m:ℝ)
  obtain ⟨tp,_,_,_,k,_,n⟩ := parameters (D := m) (d := 0) (by omega) hm rfl
  have b := scaled_factors (m+1) (m-1) t tp.ne'
  dsimp only at b
  change ((m+1:ℕ):ℝ)*t = 1+t at k
  change ((m-1:ℕ):ℝ)*t = 1-t at n
  rw [k,n] at b
  simp only [show 1+t-t=1 by ring, show 1-t-t=1-2*t by ring, show 1-t-3*t=1-4*t by ring,
    show 1-t+2*t=1+t by ring,mul_one] at b
  exact b

theorem M_factors (hm : 24 ≤ m) :
    let t := 1/(m:ℝ)
    omega' (m+1) m = 1/(1-3*t) ∧
    omega (m+1) m = (1+t)/(1-t) ∧
    sigma m = (1+2*t)^2/(8*(1-t)^2) ∧
    Escape.F1 m = 12*t/(1-t)+2*t/(1-3*t) ∧
    Escape.F2 m = 6*Uniform.T₂ m*t + 6*t/(1-t) := by
  let t := 1/(m:ℝ)
  obtain ⟨tp,_,_,_,k,n,_⟩ := parameters (D := m) (d := 0) (by omega) (by omega : 12 ≤ m) rfl
  have b := scaled_factors (m+1) m t tp.ne'
  dsimp only at b
  change ((m+1:ℕ):ℝ)*t = 1+t at k
  change (m:ℝ)*t = _ at n
  rw [k,n] at b
  simp only [show 1+t-t=1 by ring, (Uniform.floors m (by omega)).1, Nat.cast_one,
    mul_one,one_mul,div_one] at b
  exact b

end
end V6.DCount
