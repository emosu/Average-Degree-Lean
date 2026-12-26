import V6.ShortCost
import V6.EPBase

/-! Convert the integer counts at a blank to the normalized
short-move estimate. The formula is valid even when o = 0. -/
namespace V6.DCount
noncomputable section
set_option maxHeartbeats 4200000

private theorem short_identity (d o k R l w e τ u : ℝ) (eq : d - 2 = o)
    (eq' : 1 - d*u + u = k*u) :
    ShortCost.expression (d*u) (d*u-2*u) u (1/k) w e τ (R*u) (l*u) =
      u^2 * (o*(k+e) + (o-R)*(o-1+τ*l) + R*(2*(o-1)/k+(1-1/k)*l) +
        (d-l)*(9*l+R) + w*l) := by
  have mixed : 1 - d*u + (1+e)*u = (k+e)*u := by linarith only [eq']
  unfold ShortCost.expression
  rw [mixed,← eq]
  ring

theorem short_numeric {D d k o R l : ℕ} (hd : 36 ≤ D) (hmin : 2 ≤ d)
    (hk : 4 ≤ k) (hs : k+d=D+1) (ho : o=d-2) (hr : R ≤ o) :
    (o:ℝ)*(k+↑(if k=4 then 4 else 2 : ℕ)) +
    ((o:ℝ)-R)*((o:ℝ)-1+EP.tau k*l) +
    R*(2*((o:ℝ)-1)/k+(1-1/(k:ℝ))*l) +
    ((d:ℝ)-l)*(9*l+R) + (11+min ((k:ℝ)-3) 9+6/k)*l ≤
      (D:ℝ)^2 * ShortCost.E D ↑(D-d:ℕ) := by
  let m : ℝ := ↑(D-d:ℕ)
  let u : ℝ := 1/(D:ℝ)
  have D36 : (36:ℝ) ≤ D := by exact_mod_cast hd
  have m3 : 3 ≤ m := by unfold m; exact_mod_cast (by omega : 3 ≤ D-d)
  have un : (0:ℝ) < D := by linarith
  have up : 0 < u := one_div_pos.mpr un
  have od : (d:ℝ) - 2 = o := by rw [ho,Nat.cast_sub hmin,Nat.cast_ofNat]
  have md : m = (D:ℝ)-d := Nat.cast_sub (by omega : d ≤ D)
  have kd : m+1 = (k:ℝ) := by
    unfold m
    exact_mod_cast (by omega : D-d+1=k)
  have mD : m ≤ (D:ℝ)-2 := by
    have two : (2:ℝ) ≤ d := by exact_mod_cast hmin
    linarith
  have s : 1-m/D = (d:ℝ)*u := by
    unfold u
    rw [md]
    field_simp
  have rm : (R:ℝ)*u ≤ 1-m/D-2*(1/(D:ℝ)) := by
    have r : (R:ℝ) ≤ o := by exact_mod_cast hr
    rw [s]
    change (R:ℝ)*u ≤ (d:ℝ)*u-2*u
    rw [← sub_mul,od]
    exact mul_le_mul_of_nonneg_right r up.le
  have ku : 1-(d:ℝ)*u+u = (k:ℝ)*u := by
    rw [← s,← kd]
    unfold u
    ring
  have same : ((k:ℝ) = 4) ↔ k=4 := by norm_cast
  have e : ShortCost.extra m = (↑(if k=4 then 4 else 2 : ℕ) : ℝ) := by
    unfold ShortCost.extra
    rw [kd,if_congr same rfl rfl]
    split <;> norm_num
  have τ : ShortCost.tau m = EP.tau k := by
    unfold ShortCost.tau EP.tau
    rw [kd]
    exact if_congr same rfl rfl
  have w : ShortCost.w₀ m = 11+min ((k:ℝ)-3) 9+6/k := by
    unfold ShortCost.w₀
    rw [kd,show m-2 = (k:ℝ)-3 by linarith]
  have p := ShortCost.estimate (l := (l:ℝ)*u) D36 m3 mD
    (mul_nonneg (Nat.cast_nonneg R) up.le) rm
  unfold ShortCost.cost at p
  dsimp only at p
  rw [s,kd,e,τ,w,short_identity _ _ _ _ _ _ _ _ _ od ku] at p
  have b := mul_le_mul_of_nonneg_left p (sq_nonneg (D:ℝ))
  have id : (D:ℝ)^2 * u^2 = 1 := by
    rw [← mul_pow]
    have prod : (D:ℝ)*u=1 := mul_div_cancel₀ _ un.ne'
    rw [prod,one_pow]
  rw [← mul_assoc,id,one_mul] at b
  exact b

end
end V6.DCount
