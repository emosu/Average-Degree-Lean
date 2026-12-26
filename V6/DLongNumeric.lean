import V6.EPBase
import V6.Loss
import V6.ExactDest

/-! Normalization of the sum over destinations, including the contribution
of the two omitted edges. The number of destinations is allowed to vary
with the coloring. -/
namespace V6.DCount
open Finset
noncomputable section
set_option maxHeartbeats 2600000

def DCost (D d k : ℕ) (q wx M : ℝ) :=
  let u := 1/(D:ℝ)
  let s := (d:ℝ)/D
  let r := s-2*u
  r*((k:ℝ)*u+16*(EP.nu k:ℝ)*u)+2*u*q+q*u*(wx+M)+
    (k:ℝ)*r/((k:ℝ)-8)*((s-3*u)*EP.Dk k+EP.theta k*q)

private theorem affine_total {α : Type} [Fintype α] [Nonempty α]
    (Z w : α → ℝ) (a b f g h r : ℝ)
    (bound : (∑ q, w q) ≤ ∑ q, (Z q*a + b + f*(g*(h + r*Z q)))) :
    Loss.mean w ≤ Loss.mean Z*a + b + f*(g*(h + r*Loss.mean Z)) := by
  have hn : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have eq (q : α) : Z q*a + b + f*(g*(h+r*Z q)) =
      b + f*g*h + (a + f*g*r)*Z q := by ring
  simp_rw [eq] at bound
  have scaled := div_le_div_of_nonneg_right bound hn.le
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,add_div,
    mul_div_cancel_left₀ _ hn.ne',mul_div_assoc] at scaled
  unfold Loss.mean
  linarith only [scaled]

theorem long_numeric {α : Type} [Fintype α] [Nonempty α] {D d k o : ℕ}
    (_hd : 0 < D) (hmin : 2 ≤ d) (_hk : 13 ≤ k) (ho : o=d-2)
    (wx M : ℝ) (Z w : α → ℝ)
    (bound : (∑ q, w q) ≤ ∑ q, (Z q * (2+wx+M) +
      (o:ℝ)*(k+16*↑(k/(k-9):ℕ)) +
      ((k:ℝ)/(k-8))*((o:ℝ)*(((o:ℝ)-1)*EP.Dk k + EP.theta k*Z q)))) :
    (1/(D:ℝ))^2 * Loss.mean w ≤ DCost D d k (1/(D:ℝ) * Loss.mean Z) wx M := by
  have avg := affine_total Z w (2+wx+M) ((o:ℝ)*(k+16*↑(k/(k-9):ℕ)))
    ((k:ℝ)/(k-8)) o (((o:ℝ)-1)*EP.Dk k) (EP.theta k) bound
  refine (mul_le_mul_of_nonneg_left avg (sq_nonneg (1/(D:ℝ)))).trans ?_
  have eq : (o:ℝ) = (d:ℝ)-2 := by rw [ho,Nat.cast_sub hmin,Nat.cast_ofNat]
  unfold DCost
  dsimp only
  rw [eq]
  unfold EP.nu
  exact le_of_eq (by ring)

theorem DCost_uniform (D d m n : ℕ) (q : ℝ) :
    DCost D d (m+1) q
      (Uniform.weight D (Uniform.lam m ((d:ℝ)/D)) m)
      (Uniform.weight D (Uniform.lam m ((d:ℝ)/D)) n) =
    Uniform.Dw D m n ((d:ℝ)/D) q := by
  have e : EP.nu (m+1) = (m+1)/(m-8) := by
    unfold EP.nu
    rw [show m+1-9 = m-8 by omega]
  unfold DCost EP.Dk EP.theta Uniform.Dw Uniform.ν
  simp only [e,Nat.cast_add,Nat.cast_one]

end
end V6.DCount
