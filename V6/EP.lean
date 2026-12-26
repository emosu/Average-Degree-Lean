import V6.EPCombine

/-! The endpoint-class bounds for ordinary destinations, short moves and
short moves with a single endpoint repeated at least k−1 times. -/
namespace V6.EP
open Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {k j o m : ℕ} {n : V → ℕ} {p : ℝ}

theorem theta_nonneg (hk : 13 ≤ k) : 0 ≤ theta k := by
  have z : (13:ℝ) ≤ k := by exact_mod_cast hk
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (le_min (by norm_num) (by linarith))) (Nat.cast_nonneg _)

theorem tau_nonneg (k : ℕ) : 0 ≤ tau k := by unfold tau; split <;> positivity

/-- The upper chord in (epcount) for a large endpoint class. -/
private theorem chord (hk : 13 ≤ k) (hp : p ≤ 1) (t : V) (ht : t ∈ big k 8 n) :
    (k:ℝ)-(2-p)*(n t:ℝ) ≤ max (18-(k:ℝ)) 0 + min 9 ((k:ℝ)-9)*p := by
  have size : k-1-8 ≤ n t := (mem_filter.mp ht).2
  have sz : (k:ℝ) ≤ n t + (9 : ℝ) := by exact_mod_cast (by omega : k ≤ n t + 9)
  have z := mul_le_mul_of_nonneg_left sz (show 0 ≤ 2-p by linarith)
  by_cases h : (k:ℝ) ≤ 18
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ 18-k),min_eq_right (by linarith : (k:ℝ)-9 ≤ 9)]
    linarith only [z]
  rw [max_eq_right (by linarith : (18:ℝ)-k ≤ 0),min_eq_left (by linarith : (9:ℝ) ≤ k-9)]
  have q := mul_nonneg (show (0:ℝ) ≤ k-18 by linarith) (sub_nonneg.mpr hp)
  linarith only [q,z]

theorem ep_long (hk : 13 ≤ k) (hn : ∑ t,n t ≤ k) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    epcount k 8 n p ≤ Dk k + theta k*p := by
  have size : (big k 8 n).card ≤ nu k := by
    have z := big_card (show 8+3 ≤ k by omega) hn
    rw [Nat.sub_sub] at z
    exact z
  have h : (13:ℝ) ≤ k := by exact_mod_cast hk
  have nonneg : 0 ≤ max (18-(k:ℝ)) 0 + min 9 ((k:ℝ)-9)*p :=
    add_nonneg (le_max_right _ _) (mul_nonneg (le_min (by norm_num) (by linarith)) hp)
  refine (epcount_le size nonneg (chord hk hp')).trans ?_
  unfold Dk theta
  exact le_of_eq (by ring)

theorem ep_short (hk : 4 ≤ k) (hn : ∑ t,n t ≤ k) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    epcount k 1 n p ≤ 1 + tau k*p := by
  have bound (t) (ht : t ∈ big k 1 n) : (k:ℝ)-(2-p)*(n t:ℝ) ≤ 2*p := by
    have size : k-1-1 ≤ n t := (mem_filter.mp ht).2
    have sz : (k:ℝ) ≤ n t + (2:ℝ) := by exact_mod_cast (by omega : k ≤ n t + 2)
    have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
    have z := mul_le_mul_of_nonneg_left sz (show 0 ≤ 2-p by linarith)
    have q := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hp')
    linarith only [q,z]
  refine (epcount_le (big_short hk hn) (by positivity : 0 ≤ 2*p) bound).trans ?_
  apply le_of_eq
  by_cases q : k = 4
  · subst k; norm_num [tau]; ring
  · simp only [tau,if_neg q,Nat.cast_one]; ring

theorem ep_strong (hk : 4 ≤ k) (hn : ∑ t,n t ≤ k)
    (strong : ∃ t, k-1 ≤ n t) (hp' : p ≤ 1) :
    epcount k 1 n p ≤ 2/k + (1-1/(k:ℝ))*p := by
  obtain ⟨t,ht⟩ := strong
  rw [epcount,big_single hk hn ht,sum_singleton]
  have sz : (k:ℝ) ≤ n t + (1:ℝ) := by exact_mod_cast (by omega : k ≤ n t + 1)
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have pos : 0 < (k:ℝ) := by linarith
  have u := mul_le_mul_of_nonneg_left sz (show 0 ≤ 2-p by linarith)
  field_simp
  apply div_le_div_of_nonneg_right _ pos.le
  linarith only [u]

theorem outside_long (hk : 13 ≤ k) (hn : ∑ t,n t ≤ k) :
    (raw k 8 o m n : ℝ)/k ≤ (↑(o-1 : ℕ) : ℝ)*Dk k + theta k*m :=
  ep_apply (by omega) hn (theta_nonneg hk) (ep_long hk hn (p0_nonneg _ _) (p0_le _ _))

theorem outside_short (hk : 4 ≤ k) (hn : ∑ t,n t ≤ k) :
    (raw k 1 o m n : ℝ)/k ≤ (↑(o-1 : ℕ) : ℝ) + tau k*m := by
  simpa only [mul_one] using
    ep_apply (o := o) (m := m) (by omega) hn (tau_nonneg k)
      (ep_short hk hn (p0_nonneg _ _) (p0_le _ _))

theorem outside_strong (hk : 4 ≤ k) (hn : ∑ t,n t ≤ k) (strong : ∃ t, k-1 ≤ n t) :
    (raw k 1 o m n : ℝ)/k ≤ 2*(↑(o-1 : ℕ) : ℝ)/k + (1-1/(k:ℝ))*m := by
  have h : (4:ℝ) ≤ k := by exact_mod_cast hk
  have nonneg : 0 ≤ 1-1/(k:ℝ) := sub_nonneg.mpr
    ((div_le_one (by linarith : 0 < (k:ℝ))).mpr (by linarith))
  refine (ep_apply (o := o) (m := m) (by omega) hn nonneg
    (ep_strong hk hn strong (p0_le _ _))).trans ?_
  exact le_of_eq (by ring)

end
end V6.EP
