import V6.UniformDefs

/-! Mark-row denominators for Appendix A. Here n₀=m, t=1/m.
The argument T is the second floor in the row. -/
namespace V6.Uniform
noncomputable section

def markSigma (t : ℝ) := 8*(1-t)^2-(1+2*t)^2
def markDen (s t : ℝ) := (1-6*t)*(1-3*t)*((1-s)*(1+t))*markSigma t

def markNum (s t T : ℝ) :=
  let u := (1-s)*t
  let H := (1-s)*(1+t)
  let r := s-2*u
  let f := (1-2*u)*(1-3*u)
  let A := (1-6*t)*((2/3-11*u)*(1+r)+s*(2/3-11*u)+2/3*u)+2*(1+t)*s*u
  let N := 8*(1-t)*r*((1-t)*f+H^2*(12*t*(1-3*t)+2*t*(1-t))+
    H*(s-3*u)*(6*T*t*(1-t)+6*t)*(1-3*t)+(1+t)*(1-3*t)*H*(1-2*u))
  A*H*(1-3*t)*markSigma t + r*u*(1-3*t)*(1-6*t)*markSigma t + (1-6*t)*N

def markCleared (s t h : ℝ) :=
  markDen s t*((1-2*s)^3*(29/10-(1-s) -
    (3+1/16+9/8*h^2+40*((1-s)*t))/4)+(s*(1-2*s)^2+2*s^3)/4) -
    (1-2*s)^3*(11/12)*markNum s t 4

def lowerMark (s t : ℝ) := markCleared s t (1-6*s)
def upperMark (s t : ℝ) := markCleared s t 0

end
end V6.Uniform
