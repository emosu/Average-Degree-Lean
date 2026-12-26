import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Exact polynomial certificates for Appendix B. Each quartic in the
discriminant test is written in the basis (r-x)^(4-i) (x-l)^i.
The equality with this expansion is checked by ring.
-/

namespace V6.Weights

set_option maxHeartbeats 1500000

private theorem bern4 {x l r F : ℝ} (hl : l ≤ x) (hh : x ≤ r) (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : F =
      a * (r - x)^4 + b * (r - x)^3 * (x - l) + c * (r - x)^2 * (x - l)^2 +
      d * (r - x) * (x - l)^3 + e * (x - l)^4) : 0 ≤ F := by
  rw [h]
  have h₀ := sub_nonneg.mpr hl
  have h₁ := sub_nonneg.mpr hh
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg ha (pow_nonneg h₁ 4))
    (mul_nonneg (mul_nonneg hb (pow_nonneg h₁ 3)) h₀))
    (mul_nonneg (mul_nonneg hc (pow_nonneg h₁ 2)) (pow_nonneg h₀ 2)))
    (mul_nonneg (mul_nonneg hd h₁) (pow_nonneg h₀ 3)))
    (mul_nonneg he (pow_nonneg h₀ 4))

private theorem quadratic {A B H z : ℝ} (hh : 0 < H) (hd : 0 ≤ 4*A*H-B^2) :
    0 ≤ A + B*z + H*z^2 := by
  apply nonneg_of_mul_nonneg_left _ hh
  linarith only [hd, sq_nonneg (B + 2*H*z)]

/- Appendix B.1, the two nontrivial pair tests. -/
theorem pairQ0 (x z : ℝ) (hl : 0 ≤ x) (hh : x ≤ 1 / 10) :
    0 ≤ ((1 / 5) + (-353 / 210) * x + (-79 / 42) * x ^ 2) + ((-6 / 5) + (15193 / 1680) * x + (-619 / 84) * x ^ 2) * z + ((12 / 5) + (619 / 84) * x) * z ^ 2 := by
  apply quadratic
  · linarith
  refine bern4 hl hh (4800) (643910 / 21) (437280517 / 9408) (295654165 / 14112) (7873975 / 28224) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem pairQ1 (x z : ℝ) (hl : 0 ≤ x) (hh : x ≤ 1 / 10) :
    0 ≤ ((1 / 5) + (9 / 4) * x + (-781 / 20) * x ^ 2 + (111 / 2) * x ^ 3) + ((-6 / 5) + (5 / 16) * x + (935 / 84) * x ^ 2) * z + ((12 / 5) + (619 / 84) * x) * z ^ 2 := by
  apply quadratic
  · linarith
  refine bern4 hl hh (4800) (996350 / 21) (38233001 / 448) (27750445 / 672) (3134375 / 28224) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

/- Fixed roots. The four possibilities are the K cost and the three g costs. -/
theorem fixedQ0 (x z : ℝ) (hl : 0 ≤ x) (hh : x ≤ 1 / 10) :
    0 ≤ ((11843 / 72000) + (-54923 / 44800) * x + (-2 / 3) * x ^ 2) + ((-54329 / 72000) + (23749 / 6400) * x) * z + ((11 / 10)) * z ^ 2 := by
  apply quadratic
  · norm_num
  refine bern4 hl hh (800222159 / 518400) (92612996531 / 14515200) (635501830843 / 77414400) (400792630249 / 116121600) (18388185233 / 232243200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem fixedQ1 (x z : ℝ) (hl : 0 ≤ x) (hh : x ≤ 1 / 10) :
    0 ≤ ((20243 / 72000) + (-240929 / 134400) * x) + ((-68699 / 72000) + (30149 / 6400) * x + (-1) * x ^ 2) * z + ((1639 / 1600)) * z ^ 2 := by
  apply quadratic
  · norm_num
  refine bern4 hl hh (1252537259 / 518400) (164151850151 / 14515200) (1317589329403 / 77414400) (1146337437769 / 116121600) (404967554513 / 232243200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem fixedQ2 (x z : ℝ) (hl : 0 ≤ x) (hh : x ≤ 1 / 10) :
    0 ≤ ((20243 / 72000) + (-240929 / 134400) * x) + ((-958367 / 936000) + (29893 / 6400) * x + (-12 / 13) * x ^ 2) * z + ((5357 / 5200)) * z ^ 2 := by
  apply quadratic
  · norm_num
  refine bern4 hl hh (96547482671 / 87609600) (16155591265721 / 2453068800) (140967664429651 / 13083033600) (24673513718381 / 3924910080) (7806977777797 / 7849820160) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem fixedQ3 (x z : ℝ) (hl : 0 ≤ x) (hh : x ≤ 1 / 10) :
    0 ≤ ((20243 / 72000) + (-240929 / 134400) * x) + ((-73259 / 72000) + (26821 / 6400) * x) * z + ((759 / 800)) * z ^ 2 := by
  apply quadratic
  · norm_num
  refine bern4 hl hh (164316239 / 518400) (8688735217 / 2903040) (411911285467 / 77414400) (68062596101 / 23224320) (66377246897 / 232243200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

/- Appendix B.2. The three indices are interval, cost, and branch of R. -/
theorem tailQ000 (x z : ℝ) (hl : 1 / 3 ≤ x) (hh : x ≤ 5 / 8) :
    0 ≤ ((43 / 200) + (-77 / 300) * x) + ((-461 / 1000) + (37 / 100) * x + (-121 / 3600) * x ^ 2) * z + ((11 / 15) * x) * z ^ 2 := by
  apply quadratic
  · linarith
  refine bern4 hl hh (4204540016 / 3038765625) (20550814328 / 1012921875) (9459298061 / 225093750) (25927502161 / 900375000) (54516198791 / 9604000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem tailQ001 (x z : ℝ) (hl : 1 / 3 ≤ x) (hh : x ≤ 5 / 8) :
    0 ≤ ((61 / 200) + (-5 / 12) * x) + ((-461 / 1000) + (37 / 100) * x + (-121 / 3600) * x ^ 2) * z + ((11 / 15) * x) * z ^ 2 := by
  apply quadratic
  · linarith
  refine bern4 hl hh (19258876016 / 3038765625) (38627422328 / 1012921875) (13577698061 / 225093750) (28512590161 / 900375000) (30185958791 / 9604000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem tailQ010 (x z : ℝ) (hl : 1 / 3 ≤ x) (hh : x ≤ 5 / 8) :
    0 ≤ ((43 / 200) + (-29 / 900) * x) + ((-3049 / 9000) + (-27 / 100) * x + (-11 / 300) * x ^ 2) * z + ((11 / 15) * x + (-121 / 3600) * x ^ 2) * z ^ 2 := by
  apply quadratic
  · linarith only [hl, hh, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
  refine bern4 hl hh (1302844352 / 1012921875) (17251450208 / 1012921875) (4567665698 / 112546875) (2638153023 / 75031250) (6194559151 / 600250000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem tailQ011 (x z : ℝ) (hl : 1 / 3 ≤ x) (hh : x ≤ 5 / 8) :
    0 ≤ ((61 / 200) + (-173 / 900) * x) + ((-3049 / 9000) + (-27 / 100) * x + (-11 / 300) * x ^ 2) * z + ((11 / 15) * x + (-121 / 3600) * x ^ 2) * z ^ 2 := by
  apply quadratic
  · linarith only [hl, hh, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
  refine bern4 hl hh (892041536 / 144703125) (4997829344 / 144703125) (939429914 / 16078125) (406409289 / 10718750) (673925593 / 85750000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem tailQ100 (x z : ℝ) (hl : 5 / 8 ≤ x) (hh : x ≤ 1) :
    0 ≤ ((11 / 54) + (-7 / 75) * x) + ((-567119 / 864000) + (4033 / 9600) * x + (-1089 / 6400) * x ^ 2) * z + ((-11 / 20) + (33 / 20) * x) * z ^ 2 := by
  apply quadratic
  · linarith
  refine bern4 hl hh (207831853619519 / 60466176000000) (30380712991049 / 944784000000) (2757413111759 / 39366000000) (212425827449 / 3690562500) (14950276319 / 922640625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem tailQ101 (x z : ℝ) (hl : 5 / 8 ≤ x) (hh : x ≤ 1) :
    0 ≤ ((17 / 54) + (-61 / 225) * x) + ((-567119 / 864000) + (4033 / 9600) * x + (-1089 / 6400) * x ^ 2) * z + ((-11 / 20) + (33 / 20) * x) * z ^ 2 := by
  apply quadratic
  · linarith
  refine bern4 hl hh (207831853619519 / 60466176000000) (24249492511049 / 944784000000) (1662552311759 / 39366000000) (78989667449 / 3690562500) (1264516319 / 922640625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem tailQ110 (x z : ℝ) (hl : 5 / 8 ≤ x) (hh : x ≤ 1) :
    0 ≤ ((11 / 54) + (7 / 225) * x) + ((-2803 / 6750) + (-367 / 1200) * x + (-33 / 400) * x ^ 2) * z + ((-3641 / 6400) + (5643 / 3200) * x + (-1089 / 6400) * x ^ 2) * z ^ 2 := by
  apply quadratic
  · linarith only [hl, hh, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
  refine bern4 hl hh (104980381679 / 236196000000) (283764116831 / 14762250000) (65635054447 / 1230187500) (46669008296 / 922640625) (14761615424 / 922640625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

theorem tailQ111 (x z : ℝ) (hl : 5 / 8 ≤ x) (hh : x ≤ 1) :
    0 ≤ ((17 / 54) + (-11 / 75) * x) + ((-2803 / 6750) + (-367 / 1200) * x + (-33 / 400) * x ^ 2) * z + ((-3641 / 6400) + (5643 / 3200) * x + (-1089 / 6400) * x ^ 2) * z ^ 2 := by
  apply quadratic
  · linarith only [hl, hh, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
  refine bern4 hl hh (104980381679 / 236196000000) (190845290831 / 14762250000) (32758490947 / 1230187500) (15074148296 / 922640625) (2016751424 / 922640625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  ring

end V6.Weights
