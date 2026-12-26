import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
Appendix A, denominator-cleared expressions for the comparison at a root.
Use t=1/m, u=(1-s)t and H=(1-s)(1+t). Each term with k=m+1 is
first rewritten by multiplying its numerator and denominator by t.
-/
namespace V6.Uniform
noncomputable section

def d (t : ℝ) := 1-7*t
def denN (early : Bool) (t : ℝ) :=
  if early then (1-t)*(1-2*t)*(1-4*t)
  else (1-t)*(1-4*t)*(8*(1-2*t)^2-(1+t)^2)

def destN (s t q β lam ν dk θ : ℝ) :=
  let u := (1-s)*t
  let r := s-2*u
  let H := (1-s)*(1+t)
  d t*(r*(H+16*ν*u)+q*(20*u+lam*(β+2/3-22*u))) +
    r*((s-3*u)*(1+t+dk)+θ*q)

def exclN (s t β α : ℝ) :=
  let u := (1-s)*t
  let r := s-2*u
  d t*((α-11*u)*(1+r)+s*(β-11*u)+α*u)+2*(1+t)*s*u

def fN (s t q T₁ T₂ : ℝ) :=
  let u := (1-s)*t
  let H := (1-s)*(1+t)
  let f := (1-2*u)*(1-3*u)
  let F₁ := 12*T₁*t*(1-t)*(1-4*t)+2*t*(1-t)*(1-2*t)
  let F₂ := 6*T₂*t*(1-2*t)*(1-4*t)+6*T₁*t*(1-t)*(1-4*t)
  (1-t)*(1-2*t)*f+(1-q)*(H*F₁+(s-3*u)*F₂)

def numN (early : Bool) (s t q T₁ T₂ : ℝ) :=
  let u := (1-s)*t
  let H := (1-s)*(1+t)
  let r := s-2*u
  if early then
    r*(fN s t q T₁ T₂ + (1-q)*(2*H+3*(s-3*u))*denN true t)
  else r*8*(1-2*t)*(fN s t q T₁ T₂ + (1+t)*(1-4*t)*(1-2*u))

def numX (early : Bool) (s t q β α T₁ T₂ : ℝ) :=
  let u := (1-s)*t
  let r := s-2*u
  denN early t*(exclN s t β α*(1-q)+
    d t*((2*(α-10*u)+1/4)*(s-q-u)+r*u)) + d t*numN early s t q T₁ T₂

def M (s t w : ℝ) :=
  9*(2*(11/40)*(7/4)*s-(11/40)^2*(s+(9*s^2+13*t)/4))-41/16-w^2

/-- The scale factor of the comparison is denV * d * denN, where
v = vnum / denV and denV equals 1 or s. -/
def cleared (early : Bool) (s t q β α lam ν dk θ T₁ T₂ w denV vnum sv h z b : ℝ) :=
  let scale := denV * d t * denN early t
  let P := denV * denN early t * 4*(11/40)*lam*
    ((7/4)*q*d t - (11/40)*destN s t q β lam ν dk θ)
  let Q := sv * (denV*d t*denN early t*2*((29/10)*(1-q)-(2/11)*(s-q-(1-s)*t)) -
    vnum*numX early s t q β α T₁ T₂)
  h*(P+Q-scale)+scale*(z+b*M s t w)

def lowScore (s t q : ℝ) :=
  cleared false s t q (2/3) (2/3) (3/5) 1 0 (9*t) 1 4 0 1 (11/12) (s*(11/12))
    (2/3-11*((1-s)*t)) ((1-3*s)*(2/3-s)) ((1-s)*t)

def midScore (s t q : ℝ) :=
  cleared false s t q (1-s) (2/3) (3/5) 1 0 (9*t) 1 4 0 1 (11/12) (s*(11/12))
    (1-11*t) 0 t

def highScore (s t q : ℝ) :=
  cleared false s t q (1-s) (1-2*s/3) 1 1 0 (9*t) 1 4 0 s (4/11) (4/11)
    (1-11*t) 0 t

def earlyScore (m : ℕ) (s q : ℝ) :=
  let t := 1/(m:ℝ)
  let ν : ℝ := if m = 12 then 3 else 2
  let dk := ν*max (17*t-1) 0
  let θ := ν*min (9*t) (1-8*t)
  let T₁ : ℝ := if m ≤ 14 then 2 else 1
  let T₂ : ℝ := if m ≤ 13 then 8 else if m = 14 then 7 else if m ≤ 16 then 5 else 4
  cleared true s t q (1-s) (1-2*s/3) (5/6) ν dk θ T₁ T₂
    (max (29/10-(2/11)*(m:ℝ)) 0) s (4/11) (4/11) (1-11*t) 0 t

end
end V6.Uniform
