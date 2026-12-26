import V6.FinalCostScale

/-! The direct and joint formulas are exactly the remaining-test
part of the denominator-cleared vertex comparison. -/
namespace V6.DCount
noncomputable section
set_option maxHeartbeats 3000000
variable {j k D n d m : ℕ} {d₀ b₀ R₀ B₀ N : ℝ}

open Saving

private theorem z_common (r b H v f t L M : ℝ) (ht : t ≤ 1/12) :
    1/(1-4*t)*f*r/1 +
      r*b*((12*L*t/(1-2*t)+2*t/(1-4*t))*H+(6*M*t/(1-t)+6*L*t/(1-2*t))*v) =
    r*((1-t)*(1-2*t)*f +
        b*(H*(12*L*t*(1-t)*(1-4*t)+2*t*(1-t)*(1-2*t))+
          v*(6*M*t*(1-2*t)*(1-4*t)+6*L*t*(1-t)*(1-4*t)))) / Uniform.denN true t := by
  have h1 : 0 < 1-t := by linarith
  have h2 : 0 < 1-2*t := by linarith
  have h4 : 0 < 1-4*t := by linarith
  simp only [Uniform.denN,if_true,div_one]
  field_simp
  ring

private theorem z_direct (r b H v t L : ℝ) (ht : t ≤ 1/12) :
    r*L/Uniform.denN true t + r*b*(2*H+3*v) =
    r*(L+b*(2*H+3*v)*Uniform.denN true t)/Uniform.denN true t := by
  have hn := Uniform.den_pos true _ ht
  field_simp
  ring

private theorem z_joint (r t u L : ℝ) (ht : t ≤ 1/12) :
    (r*L/Uniform.denN true t + (1+t)/((1-t)*(1-2*t))*(1-2*u)*r) /
        (1-(1+t)^2/(8*(1-2*t)^2)) =
    r*8*(1-2*t)*(L+(1+t)*(1-4*t)*(1-2*u))/Uniform.denN false t := by
  have h1 : 0 < 1-t := by linarith
  have h2 : 0 < 1-2*t := by linarith
  have h4 : 0 < 1-4*t := by linarith
  have hp : 0 < 8*(1-2*t)^2-(1+t)^2 := by linarith [sq_nonneg t]
  have eq : 1-(1+t)^2/(8*(1-2*t)^2) =
      (8*(1-2*t)^2-(1+t)^2)/(8*(1-2*t)^2) := by
    rw [sub_div,div_self (by positivity)]
  rw [eq]
  simp only [Uniform.denN,if_true,Bool.false_eq_true,if_false]
  field_simp
  ring

theorem FiniteCost_Z (hd : 0 < D) (hm : 12 ≤ m) (sum : m+d=D) (q : ℝ) :
    FiniteCost 2 (m+1) D (m-1) 1 (1-q) d =
      Initial.NZ m ((d:ℝ)/D) (1/(m:ℝ)) q := by
  obtain ⟨_,ht,hu,hh,_⟩ := parameters hd hm sum
  obtain ⟨a,b,c,p,z⟩ := Z_factors hm
  let s := (d:ℝ)/D
  let t := 1/(m:ℝ)
  let u := (1-s)*t
  let r := s-2*u
  let H := (1-s)*(1+t)
  let v := s-3*u
  let L := Uniform.fN s t q (Uniform.T₁ (m-1)) (Uniform.T₂ (m-1))
  have core : stageI (m+1) D (m-1) 1 d + stageE (m+1) D (m-1) (1-q) d =
      r*L/Uniform.denN true t := by
    unfold stageI stageE
    dsimp only
    rw [a,p,z,f_rewrite,← hh,← hu]
    exact z_common r (1-q) H v ((1-2*u)*(1-3*u)) t
      (Uniform.T₁ (m-1)) (Uniform.T₂ (m-1)) ht
  unfold FiniteCost Initial.NZ Uniform.numN
  dsimp only
  rw [core]
  by_cases early : m ≤ 17
  · rw [if_pos (by omega : m+1 ≤ 18),if_pos (show Uniform.early m = true by
      simp [Uniform.early,early]),show Uniform.early m = true by simp [Uniform.early,early]]
    unfold stageDirect
    dsimp only
    rw [← hh,← hu]
    exact z_direct r (1-q) H v t L ht
  · have e : Uniform.early m = false := by simp [Uniform.early,early]
    rw [if_neg (by omega : ¬ m+1 ≤ 18),e,if_neg (by decide : ¬ false=true),b,c,
      ← mul_one_div (2:ℝ) (D:ℝ),← hu]
    exact z_joint r t u L ht

end
end V6.DCount
