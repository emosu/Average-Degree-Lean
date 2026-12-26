import Mathlib.Data.Real.Basic

namespace V6.Color

noncomputable def price (β : ℝ) (p : ℕ) : ℝ :=
  if p = 0 then 0 else (p : ℝ) - 1 + β

end V6.Color
