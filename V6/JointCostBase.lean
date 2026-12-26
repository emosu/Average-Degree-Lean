import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt

/-! Scalar forms of the error bounds for Lemma 6.3. Here d is the degree
of x, k the number of its missing colors, b the bound on palette size. -/
namespace V6.Joint
noncomputable section

def firstAllowance (D d k : ℕ) (fixed : Bool) : ℝ :=
  let L := Real.log D
  if fixed then ((k:ℝ)+1)*(99*L^2) + L*((k:ℝ)*(L+13*Real.sqrt D))
  else (d:ℝ)/((k:ℝ)+1)

def dropped (k : ℕ) (fixed : Bool) : ℝ :=
  if fixed then (k:ℝ)+1 else 1

def edgeAllowance (D d k b : ℕ) (fixed : Bool) : ℝ :=
  let L := Real.log D
  let O := dropped k fixed
  O*L^2*d +
  O*((d:ℝ)*D/L + (if fixed then 4*(D:ℝ) else (d:ℝ))) +
  (if fixed then (D:ℝ)*L*((k:ℝ)*(L+13*Real.sqrt D)) else 0) +
  (d:ℝ)*(O+1+(b:ℝ)*(1+b))*(99*L^2+1)

def edgeRate (D k b : ℕ) (fixed : Bool) : ℝ :=
  let L := Real.log D
  let O := dropped k fixed
  O/L + (O+b)/L^2

end
end V6.Joint
