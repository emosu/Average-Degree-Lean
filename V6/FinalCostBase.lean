import V6.FSavingNet
import V6.EscapeCosts

/-! The finite test budget in Section 5. The direct range corresponds
to k = m + 1 ≤ 18. The joint range uses the saving before division. -/
namespace V6.DCount
noncomputable section
set_option maxHeartbeats 3000000
variable {j k D n d m : ℕ} {d₀ b₀ R₀ B₀ N : ℝ}

open Saving

def stageI (k D n : ℕ) (d₀ : ℝ) (d : ℕ) : ℝ :=
  omega' k n*f D*((d:ℝ)/D-2*(1/(D:ℝ)))/d₀

def stageE (k D n : ℕ) (b₀ : ℝ) (d : ℕ) : ℝ :=
  let s := (d:ℝ)/D
  let u := 1/(D:ℝ)
  (s-2*u)*b₀*(Escape.F1 n*((k:ℝ)*u)+Escape.F2 n*(s-3*u))

def stageDirect (k D : ℕ) (b₀ : ℝ) (d : ℕ) : ℝ :=
  let s := (d:ℝ)/D
  let u := 1/(D:ℝ)
  (s-2*u)*b₀*(2*((k:ℝ)*u)+3*(s-3*u))

def FiniteCost (_j k D n : ℕ) (d₀ b₀ : ℝ) (d : ℕ) : ℝ :=
  let I := stageI k D n d₀ d
  let ε := stageE k D n b₀ d
  if k ≤ 18 then I + ε + stageDirect k D b₀ d else
    (I + ε + omega k n*(1-2/(D:ℝ))*((d:ℝ)/D-2*(1/(D:ℝ))))/(1-sigma n)

theorem final_direct (hj : j=1 ∨ j=2) (eq : k=n+j) (hn : 11 ≤ n) (early : k ≤ 18)
    (hD : 36 ≤ D) (hd : 0 < d₀) (hp : 0 ≤ B₀) (hs : R₀ ≤ omega k n*B₀)
    (cost : N ≤ (stageI k D n d₀ d - omega' k n*f D*B₀/d₀) + stageE k D n b₀ d +
      stageDirect k D b₀ d) :
    N ≤ FiniteCost j k D n d₀ b₀ d - f D*R₀/d₀ := by
  simp only [FiniteCost,if_pos early]
  linarith only [cost,direct_save hj eq hn hD hd hp hs]

theorem final_joint (hj : j=1 ∨ j=2) (eq : k=n+j) (hn : 11 ≤ n) (late : 19 ≤ k)
    (hD : 36 ≤ D) (hd : 0 < d₀) (hu : d₀ ≤ 1) (hp : 0 ≤ B₀) (hs : R₀ ≤ omega k n*B₀)
    (cost : N ≤ (stageI k D n d₀ d - omega' k n*f D*B₀/d₀) + stageE k D n b₀ d +
      omega k n*(1-2/(D:ℝ))*(((d:ℝ)/D-2*(1/(D:ℝ)))-B₀) +
      (sigma n*N + 2*omega k n*f D*B₀ - f D*R₀)) (hr : 0 ≤ R₀) :
    N ≤ FiniteCost j k D n d₀ b₀ d - f D*R₀/d₀ := by
  have small := sigma_lt hn
  have gain := net hj eq (by omega) hD hd hu hp hs cost
  have nonneg : 0 ≤ sigma n := by unfold sigma; positivity
  have bonus := mul_nonneg nonneg (div_nonneg (mul_nonneg (f_nonneg hD) hr) hd.le)
  simp only [FiniteCost,if_neg (show ¬ k ≤ 18 by omega)]
  rw [le_sub_iff_add_le,le_div_iff₀ (sub_pos.mpr small)]
  linarith only [gain,bonus]

end
end V6.DCount
