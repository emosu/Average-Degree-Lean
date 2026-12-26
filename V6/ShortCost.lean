import V6.ShortCostLarge

/-! The numerical conclusion of the short-move calculation holds
pointwise, before taking the mean over the prescribed colorings.
No division by s−2/Δ is used, so degrees 2 and 3 are included. -/
namespace V6.ShortCost
noncomputable section
set_option maxHeartbeats 1800000

def w₀ (m : ℝ) := 11+min (m-2) 9+6/(m+1)
def extra (m : ℝ) : ℝ := if m+1 = 4 then 4 else 2
def tau (m : ℝ) : ℝ := if m+1 = 4 then 1 else 2/(m+1)

def cost (D m R l : ℝ) :=
  let s := 1-m/D
  let u := 1/D
  expression s (s-2*u) u (1/(m+1)) (w₀ m) (extra m) (tau m) R l

def E (D m : ℝ) :=
  let s := 1-m/D
  if m < 12 then 5*s else s+(9*s^2+13/m)/4

variable {D m R l : ℝ}

theorem estimate (hD : 36 ≤ D) (hm : 3 ≤ m) (_hu : m ≤ D-2)
    (hr : 0 ≤ R) (hR : R ≤ 1-m/D-2*(1/D)) :
    cost D m R l ≤ E D m := by
  have dp : 0 < D := by linarith
  have mp : 0 < m := by linarith
  have kp : 0 < m+1 := by linarith
  have p := div_pos zero_lt_one kp
  have u := div_pos zero_lt_one dp
  unfold E cost
  dsimp only
  split
  · rename_i low
    have pp : 1/(m+1) ≤ 1/4 := div_le_div_of_nonneg_left zero_le_one
      (by norm_num) (by linarith)
    have a : 22*(1/D) ≤ 1-m/D := by
      have z := (div_le_one dp).mpr (show 22+m ≤ D by linarith)
      rw [add_div] at z
      simp only [div_eq_mul_inv] at z ⊢
      linarith only [z]
    have b : 3*(1/D) ≤ 1-(1-m/D) := by
      have z := div_le_div_of_nonneg_right hm dp.le
      simp only [div_eq_mul_inv] at z ⊢
      linarith only [z]
    have q : 0 ≤ w₀ m := by
      unfold w₀
      have t : 0 ≤ min (m-2) 9 := le_min (by linarith) (by norm_num)
      positivity
    have q' : w₀ m ≤ 22 := by
      unfold w₀
      rw [show 6/(m+1) = 6*(1/(m+1)) by ring]
      linarith only [pp,min_le_right (m-2) (9:ℝ)]
    have z : extra m ≤ 4 := by unfold extra; split <;> norm_num
    have v : 0 ≤ tau m := by unfold tau; split <;> positivity
    have v' : tau m ≤ 1 := by
      unfold tau
      split
      · exact le_rfl
      · rw [show 2/(m+1) = 2*(1/(m+1)) by ring]
        linarith only [pp]
    exact small hr hR (by linarith) a b u.le p.le pp q q' z v v'
  · rename_i high
    have g := le_of_not_gt high
    have nk : m+1 ≠ 4 := by linarith
    have et : extra m = 2 := if_neg nk
    have tt : tau m = 2*(1/(m+1)) := by
      rw [tau,if_neg nk]
      ring
    have ht : 1/m ≤ 1/12 := div_le_div_of_nonneg_left zero_le_one (by norm_num) g
    have wt : w₀ m = 20+6*(1/(m+1)) := by
      rw [w₀,min_eq_right (by linarith : 9 ≤ m-2)]
      ring
    have pt : 1/(m+1) ≤ 1/m := div_le_div_of_nonneg_left zero_le_one mp (by linarith)
    have tp : 9*(1/m)/10 ≤ 1/(m+1) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<10)]
      rw [show 9*(1/m) = 9/m by ring,show 1/(m+1)*10 = 10/(m+1) by ring]
      rw [div_le_div_iff₀ mp kp]
      linarith
    have yt : 1/D = (m/D)*(1/m) := by field_simp
    rw [et,tt,show 13/m = 13*(1/m) by ring]
    exact large hr hR rfl u.le yt (div_nonneg mp.le dp.le) (by ring)
      (one_div_pos.mpr mp).le ht tp pt wt

end
end V6.ShortCost
