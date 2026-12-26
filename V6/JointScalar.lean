import V6.JointScalarEdge

/-! Bootstrap the unknown expected terminal weight and obtain the
two uniform thresholds. F, C and Y are all unnormalized expectations. -/
namespace V6.Joint
open Real
noncomputable section
set_option maxHeartbeats 1600000

theorem Scalar.bootstrap {t f c a y : ℝ} (pt : 0 < t) (st : t ≤ 1/100000)
    (hf : f ≤ 650*t) (hc : c ≤ 52000*t+28*t*y) (ha : a ≤ 270*t)
    (yp : 0 ≤ y) (hy : y ≤ 3+a+c) : f+c+a ≤ 54000*t := by
  have ub : y ≤ 8 := by
    linarith only [st,hc,ha,hy,mul_le_mul_of_nonneg_right st yp]
  linarith only [hf,hc,ha,pt,mul_le_mul_of_nonneg_left ub pt.le]

theorem scalar_thresholds {ε : ℝ} (ep : 0 < ε) :
    ∃ D₀ m₀ : ℕ, ∀ {D d k m b M : ℕ} {fixed : Bool} {F C Y : ℝ},
      D₀ ≤ D → 0 < d → d+m=D → k=m+1 →
      (b:ℝ) ≤ 22*log D → (M:ℝ) ≤ (log D)^2 →
      (fixed = true → (m:ℝ) ≤ √(log D)) → (fixed = false → m₀ ≤ m) →
      F ≤ firstAllowance D d k fixed →
      C ≤ edgeAllowance D d k b fixed + edgeRate D k b fixed * Y →
      0 ≤ Y → Y / ((d:ℝ)*D) ≤ 3 + 6*(2*(b:ℝ)+1)*M/D + C/((d:ℝ)*D) →
      F/d + C/((d:ℝ)*D) + 6*(2*(b:ℝ)+1)*M/D ≤ ε := by
  let t := min (ε/54000) (1/100000)
  have pt : 0 < t := by unfold t; positivity
  obtain ⟨D₀,u⟩ := Filter.eventually_atTop.mp (Scalar.eventually_control pt)
  obtain ⟨m₀,v⟩ := exists_nat_gt (1/t)
  refine ⟨D₀,m₀,?_⟩
  intro D d k m b M fixed F C Y hD hd sum eq hb hM hf hu hF hC yp hy
  have p := u D hD
  have he : fixed = false → 1 ≤ t*((m:ℝ)+1) := by
    intro h
    rw [mul_comm,← div_le_iff₀ pt]
    exact v.le.trans ((Nat.cast_le.mpr (hu h)).trans (by linarith))
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have pos : 0 < (d:ℝ)*D := mul_pos dp (zero_lt_one.trans_le p.one)
  have f : F/d ≤ 650*t := (div_le_iff₀ dp).mpr (hF.trans (p.first sum eq hf he))
  have c : C/((d:ℝ)*D) ≤ 52000*t+28*t*(Y/((d:ℝ)*D)) := by
    rw [← mul_div_assoc,div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
    exact hC.trans (add_le_add (p.edge sum eq hb hf)
      (mul_le_mul_of_nonneg_right (p.rate eq hb hf) yp))
  have bound := Scalar.bootstrap pt (min_le_right _ _) f c (p.deterministic hb hM)
    (div_nonneg yp pos.le) hy
  exact bound.trans (by linarith only [show t ≤ ε/54000 from min_le_left _ _])

end
end V6.Joint
