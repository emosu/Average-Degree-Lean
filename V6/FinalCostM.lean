import V6.FinalCostScale

/-! The mark range has n = m ≥ 24 and T₁ = 1. -/
namespace V6.DCount
noncomputable section
set_option maxHeartbeats 3000000
variable {j k D n d m : ℕ} {d₀ b₀ R₀ B₀ N : ℝ}

open Saving

private theorem mark_joint (r H v f t M b : ℝ) (ht : t ≤ 1/12) (hh : 0 < H) :
    (1/(1-3*t)*f*r/H +
       r*1*((12*t/(1-t)+2*t/(1-3*t))*H+(6*M*t+6*t/(1-t))*v) +
       (1+t)/(1-t)*b*r) / (1-(1+2*t)^2/(8*(1-t)^2)) =
    8*(1-t)*r*((1-t)*f+H^2*(12*t*(1-3*t)+2*t*(1-t))+
       H*v*(6*M*t*(1-t)+6*t)*(1-3*t)+(1+t)*(1-3*t)*H*b) /
      ((1-3*t)*H*Uniform.markSigma t) := by
  have h1 : 0 < 1-t := by linarith
  have h3 : 0 < 1-3*t := by linarith
  have hp : 0 < 8*(1-t)^2-(1+2*t)^2 := by linarith [sq_nonneg t]
  have eq : 1-(1+2*t)^2/(8*(1-t)^2) =
      (8*(1-t)^2-(1+2*t)^2)/(8*(1-t)^2) := by
    rw [sub_div,div_self (by positivity)]
  rw [eq,Uniform.markSigma]
  field_simp
  ring

theorem FiniteCost_M (hd : 0 < D) (hm : 24 ≤ m) (sum : m+d=D) :
    FiniteCost 1 (m+1) D m (((m+1:ℕ):ℝ)/D) 1 d =
      Initial.NM m ((d:ℝ)/D) (1/(m:ℝ)) := by
  obtain ⟨_,ht,hu,hh,_⟩ := parameters hd (by omega : 12 ≤ m) sum
  obtain ⟨a,b,c,p,z⟩ := M_factors hm
  let s := (d:ℝ)/D
  let t := 1/(m:ℝ)
  let u := (1-s)*t
  let r := s-2*u
  let H := (1-s)*(1+t)
  have hp : 0 < H := by
    change 0 < (1-(d:ℝ)/D)*(1+1/(m:ℝ))
    rw [hh]
    have dp := Nat.cast_pos (α := ℝ) |>.mpr hd
    positivity
  unfold FiniteCost
  dsimp only
  rw [if_neg (by omega : ¬ m+1 ≤ 18)]
  unfold stageI stageE
  dsimp only
  rw [a,b,c,p,z,f_rewrite,← mul_one_div ((m+1:ℕ):ℝ) (D:ℝ),← hh,
    ← mul_one_div (2:ℝ) (D:ℝ),← hu]
  exact mark_joint r H (s-3*u) ((1-2*u)*(1-3*u)) t (Uniform.T₂ m) (1-2*u) ht hp

end
end V6.DCount
