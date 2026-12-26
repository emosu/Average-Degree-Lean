import V6.UniformDefs

/-! Reduction to q=0 and q=s. -/
namespace V6.Uniform
def Aff (f : ℝ → ℝ) : Prop := ∃ a b : ℝ, ∀ q : ℝ, f q = a*q+b

theorem Aff.const (c : ℝ) : Aff (fun _ => c) :=
  ⟨0,c,fun _ => by ring⟩

theorem Aff.id : Aff (fun q => q) := ⟨1,0,fun _ => by ring⟩

theorem Aff.add {f g : ℝ → ℝ} (hf : Aff f) (hg : Aff g) : Aff (fun q => f q + g q) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  exact ⟨a+c,b+d,fun q => by dsimp only; rw [hf,hg]; ring⟩

theorem Aff.sub {f g : ℝ → ℝ} (hf : Aff f) (hg : Aff g) : Aff (fun q => f q - g q) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  exact ⟨a-c,b-d,fun q => by dsimp only; rw [hf,hg]; ring⟩

theorem Aff.mulL (c : ℝ) {f : ℝ → ℝ} (hf : Aff f) : Aff (fun q => c * f q) := by
  obtain ⟨a,b,hf⟩ := hf
  exact ⟨c*a,c*b,fun q => by dsimp only; rw [hf]; ring⟩

theorem Aff.mulR (c : ℝ) {f : ℝ → ℝ} (hf : Aff f) : Aff (fun q => f q * c) := by
  obtain ⟨a,b,hf⟩ := hf
  exact ⟨c*a,c*b,fun q => by dsimp only; rw [hf]; ring⟩

theorem Aff.neg {f : ℝ → ℝ} (hf : Aff f) : Aff (fun q => -f q) := by
  obtain ⟨a,b,hf⟩ := hf
  exact ⟨-a,-b,fun q => by dsimp only; rw [hf]; ring⟩

theorem Aff.interval {f : ℝ → ℝ} {s q : ℝ} (hf : Aff f) (hq : 0 ≤ q) (hq' : q ≤ s)
    (hl : 0 < f 0) (hh : 0 < f s) : 0 < f q := by
  obtain ⟨a,b,h⟩ := hf
  rw [h] at hl hh ⊢
  rcases le_total 0 a with ha | ha
  · linarith [mul_nonneg ha hq]
  · linarith [mul_nonneg_of_nonpos_of_nonpos ha (sub_nonpos.mpr hq')]

set_option maxHeartbeats 1400000 in
theorem score_affine (early : Bool) (s t β α lam ν dk θ T₁ T₂ w denV vnum sv h z b : ℝ) :
    Aff (fun q => cleared early s t q β α lam ν dk θ T₁ T₂ w denV vnum sv h z b) := by
  cases early <;> simp only [cleared,destN,numX,numN,fN,Bool.false_eq_true,if_false,if_true]
  all_goals
    repeat' first | exact Aff.id | exact Aff.const _ | refine Aff.add ?_ ?_ | refine Aff.neg ?_ |
      refine Aff.mulL _ ?_ | refine Aff.mulR _ ?_

end V6.Uniform
