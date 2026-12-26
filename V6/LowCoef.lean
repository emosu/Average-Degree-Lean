import V6.LowCoefWeight
import V6.LowCoefTypes

/-! Both estimates for a fixed terminal t in Lemma 3.5. -/
namespace V6.LowCoef
noncomputable section
set_option maxHeartbeats 4000000
variable {r v D N A B M C E I J S : ℝ}

private theorem Range.uv_one (h : Range r v) : 1 ≤ U r v * V r v := by
  simpa using mul_le_mul h.U1 h.V1 zero_le_one h.upos.le

private theorem Range.eps_le (h : Range r v) :
    eps r v ≤ U r v*V r v*|eps r v| :=
  (le_abs_self _).trans (by
    simpa using mul_le_mul_of_nonneg_right h.uv_one (abs_nonneg (eps r v)))

private theorem Range.v_abs (h : Range r v) :
    V r v ^ 2 ≤ U r v * V r v * (1+|eps r v|) := by
  have q : V r v ≤ U r v * (1+|eps r v|) := by
    linarith only [h.eps_eq,neg_le_abs (eps r v),
      mul_le_mul_of_nonneg_right h.U1 (abs_nonneg (eps r v))]
  linarith only [mul_le_mul_of_nonneg_right q h.vpos.le]

theorem Range.ncoef (h : Range r v) (hd : 0 < D) :
    V r v^2 + (1+tau D r v)*(U r v*V r v)*W D r v ≤
      U r v*V r v*(1+|eps r v|)*(1+a r) := by
  have hw := h.hw hd
  rw [h.VA] at hw
  have a' := mul_le_mul_of_nonneg_left (le_abs_self (eps r v)) h.apos.le
  have b : (1+tau D r v)*W D r v ≤ a r*(1+|eps r v|) := by linarith only [a',hw]
  have q := mul_le_mul_of_nonneg_left b (mul_pos h.upos h.vpos).le
  linarith only [q,h.v_abs]

theorem Range.ccoef (h : Range r v) (hd : 0 < D) :
    U r v*V r v + eps r v + U r v*V r v*(U r v+tau D r v) ≤
      U r v*V r v*(1+|eps r v|)*(2+a r+tau D r v) := by
  have d := mul_le_mul_of_nonneg_left (le_abs_self (eps r v))
    (show 0 ≤ 1+a r from add_nonneg zero_le_one h.apos.le)
  have b : U r v + tau D r v ≤ (1+a r+tau D r v)*(1+|eps r v|) := by
    linarith only [h.UA,d,mul_nonneg (h.taupos hd).le (abs_nonneg (eps r v))]
  have q := mul_le_mul_of_nonneg_left b (mul_pos h.upos h.vpos).le
  linarith only [q,h.eps_le]

private theorem Range.ecoef (h : Range r v) (hd : 0 < D) :
    U r v*V r v ≤ U r v*V r v*(1+|eps r v|)*(2+a r+tau D r v) := by
  have p := (mul_pos h.upos h.vpos).le
  have α := h.apos
  have t := h.taupos hd
  have b : 1 ≤ (1+|eps r v|)*(2+a r+tau D r v) := by
    refine one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (abs_nonneg _)) ?_
    linarith only [α,t]
  rw [mul_assoc (U r v*V r v)]
  simpa using mul_le_mul_of_nonneg_left b p

theorem uniform_point (h : Range r v) (hd : 0 < D) (n : 0 ≤ N) (k : 0 ≤ C) (e : 0 ≤ E)
    (sum : S ≤ V r v ^ 2*N + (1+tau D r v)*(U r v*V r v*I + (U r v*V r v+eps r v)*C))
    (bound : I ≤ E + W D r v*N + (U r v+tau D r v)*C) :
    2*F r v*S ≤ c*(1-a r^2)*((1+a r)*N+(1+tau D r v)*(2+a r+tau D r v)*(C+E)) := by
  have t := h.taupos hd
  have α := h.apos
  have p := h.upos
  have q := h.vpos
  have n' := mul_le_mul_of_nonneg_right (h.ncoef hd) n
  have c' := mul_le_mul_of_nonneg_right (h.ccoef hd)
    (show 0 ≤ (1+tau D r v)*C by positivity)
  have e' := mul_le_mul_of_nonneg_right (h.ecoef hd)
    (show 0 ≤ (1+tau D r v)*E by positivity)
  have i' := mul_le_mul_of_nonneg_left bound
    (show 0 ≤ (1+tau D r v)*(U r v*V r v) by positivity)
  let z := (1+a r)*N+(1+tau D r v)*(2+a r+tau D r v)*(C+E)
  have z0 : 0 ≤ z := by unfold z; positivity
  have aux : S ≤ U r v*V r v*(1+|eps r v|)*z := by
    unfold z
    linarith only [sum,n',c',e',i']
  calc
    _ ≤ 2*F r v*(U r v*V r v*(1+|eps r v|)*z) :=
      mul_le_mul_of_nonneg_left aux (mul_pos (by norm_num) h.fpos).le
    _ = 2*F r v*U r v*V r v*(1+|eps r v|)*z := by ring
    _ ≤ c*(1-a r^2)*z := mul_le_mul_of_nonneg_right h.weight_abs z0

theorem large_point (h : Range r v) (hd : 0 < D) (n : 0 ≤ N) (k : 0 ≤ C) (i : 0 ≤ I)
    (sum : S ≤ V r v ^ 2*N + (1+tau D r v)*(U r v*V r v*I + (U r v*V r v+eps r v)*C)) :
    2*F r v*S ≤ (1+3*r)*N+c*(1+3/D)*(C+I) := by
  have t := h.taupos hd
  have p := h.upos
  have q := h.vpos
  have f := h.fpos
  have rp := h.rp
  have co : 0 ≤ c := by unfold c; norm_num
  have nb : V r v^2 ≤ U r v*V r v*(1+3*r) := by
    have z := mul_le_mul h.U1 h.v_small q.le p.le
    linarith only [mul_le_mul_of_nonneg_right z q.le]
  have c' := mul_le_mul_of_nonneg_right h.eps_le k
  have i' := mul_nonneg (mul_pos p q).le (mul_nonneg (abs_nonneg (eps r v)) i)
  have ci : U r v*V r v*I + (U r v*V r v+eps r v)*C ≤
      U r v*V r v*(1+|eps r v|)*(C+I) := by linarith only [c',i']
  have aux : S ≤ U r v*V r v*(1+3*r)*N +
      (1+tau D r v)*(U r v*V r v*(1+|eps r v|)*(C+I)) := by
    exact sum.trans (add_le_add (mul_le_mul_of_nonneg_right nb n)
      (mul_le_mul_of_nonneg_left ci (by positivity)))
  have ub : 2*F r v*U r v*V r v*(1+|eps r v|) ≤ c :=
    h.weight_abs.trans (by linarith only [mul_nonneg co (sq_nonneg (a r))])
  have qq := mul_le_mul_of_nonneg_right h.weight_one (show 0 ≤ (1+3*r)*N by positivity)
  have qq' := mul_le_mul_of_nonneg_right ub (show 0 ≤ (1+tau D r v)*(C+I) by positivity)
  have zz := mul_le_mul_of_nonneg_right (h.tau_small hd) (show 0 ≤ c*(C+I) by positivity)
  have mm := mul_le_mul_of_nonneg_left aux (show 0 ≤ 2*F r v by positivity)
  linarith only [qq,qq',zz,mm]

end
end V6.LowCoef
