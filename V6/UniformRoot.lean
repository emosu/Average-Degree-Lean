import V6.RootCap
import V6.RootGain

namespace V6.Uniform
noncomputable section

set_option maxHeartbeats 2000000
def bWeight (m : ℕ) : ℝ := min (max ((m:ℝ)-2) 0) 9
def ell (Δ : ℝ) (m : ℕ) := min (max ((m:ℝ)-11) 0) (2*Δ/3-11)
def Bu (m : ℕ) : ℝ := (m:ℝ)+(7/4)^2+W m ^2-23/2
def E (m : ℕ) (s : ℝ) := if m ≤ 11 then 5*s else s+(9*s^2+13/(m:ℝ))/4
def bm (m : ℕ) (s : ℝ) :=
  bWeight m * (2*(11/40)*(7/4)*s-(11/40)^2*E m s)
def pq (m : ℕ) (s q : ℝ) :=
  P m s (1/(m:ℝ)) q + Q m s (1/(m:ℝ)) q (cap s) (T₂ (m-1))

/-- The numerical hypotheses enjoyed by normalized degrees at any vertex.
The last condition records that an integral degree is either two or at least three. -/
structure Vertex (Δ : ℝ) (m : ℕ) (s : ℝ) : Prop where
  large : 36 ≤ Δ
  eqn : (m:ℝ) = Δ*(1-s)
  degree : 2 ≤ Δ*s
  gap : Δ*s = 2 ∨ 3 ≤ Δ*s

namespace Vertex

variable {Δ s w : ℝ} {m n : ℕ}
theorem pos (x : Vertex Δ m s) : 0 < Δ := by linarith [x.large]

theorem s_pos (x : Vertex Δ m s) : 0 < s :=
  pos_of_mul_pos_right (by linarith [x.degree] : 0 < Δ*s) x.pos.le

theorem s_upper (x : Vertex Δ m s) (hm : 12 ≤ m) : s ≤ 1-12*(1/Δ) := by
  have hm' : (12:ℝ) ≤ m := by exact_mod_cast hm
  rw [← le_sub_comm, mul_one_div, div_le_iff₀ x.pos]
  linarith [x.eqn]

theorem s_lower (x : Vertex Δ m s) : 1-(m:ℝ)/36 ≤ s := by
  have hz := mul_nonneg (show (0:ℝ) ≤ m from Nat.cast_nonneg _)
    (by linarith [x.large] : 0 ≤ Δ-36)
  apply le_of_mul_le_mul_left _ x.pos
  linarith only [hz,x.eqn]

theorem u_eq (x : Vertex Δ m s) (hm : 0 < m) :
    (1-s)*(1/(m:ℝ)) = 1/Δ := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd := x.pos
  field_simp
  linarith [x.eqn]

theorem r_pos (x : Vertex Δ m s) (hm : 0 < m) :
    0 ≤ (s-2*((1-s)*(1/(m:ℝ))))*(s-3*((1-s)*(1/(m:ℝ)))) := by
  rw [x.u_eq hm, mul_one_div, mul_one_div]
  rcases x.gap with h|h
  · rw [show s = 2/Δ from (eq_div_iff x.pos.ne').mpr (by linarith), sub_self, zero_mul]
  · exact mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ x.pos).mpr (by linarith)))
      (sub_nonneg.mpr ((div_le_iff₀ x.pos).mpr (by linarith)))

theorem mark (x : Vertex Δ m s) (hs : s ≤ 1/3) :
    1-s ≤ 2*(1/2)*(29/10-(11/12)*JM m s (1/(m:ℝ)))-(1/2)^2*L s (1/(m:ℝ)) := by
  have hm : (24:ℝ) ≤ m := by
    linarith [x.eqn, x.large, mul_nonneg x.pos.le (sub_nonneg.mpr hs)]
  have hm' : 24 ≤ m := by exact_mod_cast hm
  exact mark_target m s _ hm' x.s_pos hs (one_div_pos.mpr (by linarith))
    ((div_le_iff₀ (by linarith : (0:ℝ) < m)).mpr (by linarith)) (x.r_pos (by omega))

theorem ell_scaled (x : Vertex Δ m s) (hm : 12 ≤ m) :
    ell Δ m = Δ*(β s-11*(1/Δ)) := by
  have hm' : (12:ℝ) ≤ m := by exact_mod_cast hm
  unfold ell β
  rw [max_eq_left (by linarith : (0:ℝ) ≤ m-11), mul_sub, mul_min_of_nonneg _ _ x.pos.le,
    ← x.eqn, mul_one_div, mul_div_cancel₀ _ x.pos.ne', min_sub_sub_right]
  ring_nf

theorem cap_all (x : Vertex Δ m s) (hm : 12 ≤ m) (y : Vertex Δ n w) (hn : 12 ≤ n) :
    pair s w * ell Δ n ≤ cap s * Δ-11 := by
  have hu : 1/Δ ≤ 1/36 := (div_le_iff₀ x.pos).mpr (by linarith [x.large])
  have h := root_cap s w (1/Δ) (one_div_pos.mpr x.pos) hu x.s_pos (x.s_upper hm) (y.s_upper hn)
  have he : Δ*(1/Δ) = 1 := mul_div_cancel₀ _ x.pos.ne'
  rw [y.ell_scaled hn]
  linarith only [mul_le_mul_of_nonneg_left h x.pos.le,he]

theorem small (x : Vertex Δ m s) (hm : m ≤ 11) : Bu m < bm m s := by
  have hm' : (m:ℝ) ≤ 11 := by exact_mod_cast hm
  have hs : 2/3 ≤ s := by linarith [x.s_lower]
  interval_cases m <;> norm_num [Bu,W,bm,bWeight,E] <;> linarith

theorem compare (x : Vertex Δ m s) (q : ℝ) (hq : 1/Δ ≤ q) (hq' : q ≤ s-1/Δ) :
    Bu m < bm m s + ell Δ m*pq m s q + max (Δ-3*(Δ*s)) 0*(1-s) := by
  by_cases hm : m ≤ 11
  · have hm' : (m:ℝ) ≤ 11 := by exact_mod_cast hm
    have h₁ := x.small hm
    unfold ell
    rw [max_eq_right (by linarith : (m:ℝ)-11 ≤ 0),
      min_eq_left (by linarith [x.large] : (0:ℝ) ≤ 2*Δ/3-11),
      max_eq_right (by linarith [x.eqn,x.large] : Δ-3*(Δ*s) ≤ 0)]
    simpa using h₁
  have hmr : 12 ≤ m := by omega
  have hm' : (12:ℝ) ≤ m := by exact_mod_cast hmr
  have hp : (0:ℝ) < m := by linarith
  have hs' : s < 1 := by linarith [x.s_upper hmr,one_div_pos.mpr x.pos]
  let t := 1/(m:ℝ)
  have hA : 0 < h s t*(pq m s q - 1) + (z s+b s t*M s t (W m)) :=
    root_gain m s t q hmr x.s_pos hs' x.s_lower rfl
      (le_trans (one_div_pos.mpr x.pos).le hq)
      (by rw [x.u_eq (by omega)]; exact hq') (x.r_pos (by omega))
  have hM : M s t (W m) = bm m s - 41/16 - W m ^2 := by
    unfold bm bWeight E M
    rw [if_neg hm,max_eq_left (by linarith : (0:ℝ) ≤ m-2),
      min_eq_right (by linarith : (9:ℝ) ≤ m-2)]
    dsimp [t]
    ring
  rw [hM] at hA
  unfold Bu
  rcases le_or_gt s (1/3) with hs|hs
  · have he : ell Δ m = 2*Δ/3-11 := by
      unfold ell
      apply min_eq_right
      exact le_trans (by linarith [x.eqn,mul_nonneg x.pos.le (sub_nonneg.mpr hs)]) (le_max_left _ _)
    have hz : 0 ≤ Δ-3*(Δ*s) := by linarith [mul_nonneg x.pos.le (sub_nonneg.mpr hs)]
    have heh : Δ*h s t = ell Δ m := by
      unfold h
      rw [if_pos hs,he,show (1-s)*t = 1/Δ from x.u_eq (by omega)]
      have hh : Δ*(1/Δ) = 1 := mul_div_cancel₀ _ x.pos.ne'
      linarith only [hh]
    have heb : Δ*b s t = 1 := by
      unfold b
      rw [if_pos hs,show (1-s)*t = 1/Δ from x.u_eq (by omega)]
      exact mul_div_cancel₀ _ x.pos.ne'
    have h₀ := mul_pos x.pos hA
    rw [mul_add,← mul_assoc,heh,mul_add Δ (z s),← mul_assoc Δ (b s t),heb] at h₀
    unfold z at h₀
    rw [if_pos hs] at h₀
    rw [max_eq_left hz]
    linarith only [h₀,x.eqn,he]
  · have hz : Δ-3*(Δ*s) ≤ 0 := by linarith [mul_nonneg x.pos.le (sub_nonneg.mpr hs.le)]
    have he : ell Δ m = (m:ℝ)-11 := by
      unfold ell
      rw [max_eq_left (by linarith : (0:ℝ) ≤ m-11)]
      exact min_eq_left (by linarith [x.eqn,hz])
    have hmt : (m:ℝ)*t = 1 := mul_div_cancel₀ _ hp.ne'
    have heh : (m:ℝ)*h s t = ell Δ m := by
      unfold h
      rw [if_neg (not_le.mpr hs),he]
      linarith only [hmt]
    have h₀ := mul_pos hp hA
    rw [mul_add,← mul_assoc,heh,mul_add (m:ℝ) (z s),← mul_assoc (m:ℝ) (b s t)] at h₀
    unfold z b at h₀
    rw [if_neg (not_le.mpr hs),if_neg (not_le.mpr hs),hmt] at h₀
    rw [max_eq_right hz]
    linarith only [h₀,he]

end Vertex

end
end V6.Uniform
