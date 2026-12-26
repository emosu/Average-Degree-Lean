import V6.UniformRoot
namespace V6.Uniform
noncomputable section

set_option maxHeartbeats 2200000

/-- The target n can be any truncated deficiency, including that of
a maximizer of b+λℓ on the graph. -/
def weight (Δ lam : ℝ) (n : ℕ) := bWeight n + lam*ell Δ n

/-- The formula (eq:destcost) with w=b+λℓ and w(n) in the maximum slot. -/
def Dw (Δ : ℝ) (m n : ℕ) (s q : ℝ) :=
  let u := 1/Δ
  let r := s-2*u
  let k := (m:ℝ)+1
  let Dk := 1+ν m*max (18-k) 0/k
  let θk := ν m*min 9 (k-9)/k
  r*(k*u+16*ν m*u)+2*u*q+q*u*(weight Δ (lam m s) m+weight Δ (lam m s) n)+
    k*r/(k-8)*((s-3*u)*Dk+θk*q)

def Pw (Δ : ℝ) (m n : ℕ) (s q : ℝ) :=
  4*(11/40)*lam m s*((7/4)*q-(11/40)*Dw Δ m n s q)

private theorem ratios (m : ℕ) (s t q u : ℝ) (hm : 12 ≤ m) (ht : 0 < t)
    (he : (m:ℝ)*t = 1) :
    let k := (m:ℝ)+1
    let Dk := 1+ν m*max (18-k) 0/k
    let θk := ν m*min 9 (k-9)/k
    k*(s-2*u)/(k-8)*((s-3*u)*Dk+θk*q) =
      (s-2*u)*((s-3*u)*(1+t+dk m t)+θ m t*q)/d t := by
  let k := (m:ℝ)+1
  have hm' : (12:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < k := by dsimp [k]; linarith
  have hk : 0 < k-8 := by dsimp [k]; linarith
  have hd : d t = t*(k-8) := by unfold d; dsimp [k]; linarith
  have ht₁ : 1+t = t*k := by dsimp [k]; linarith
  have hd₁ : dk m t = t*(ν m*max (18-k) 0) := by
    unfold dk
    rw [mul_left_comm t, mul_max_of_nonneg _ _ ht.le,mul_zero,
      show t*(18-k) = 17*t-1 by dsimp [k]; linarith]
  have hθ : θ m t = t*(ν m*min 9 (k-9)) := by
    unfold θ
    rw [mul_left_comm t, mul_min_of_nonneg _ _ ht.le,mul_comm t 9,
      show t*(k-9) = 1-8*t by dsimp [k]; linarith]
  change k*(s-2*u)/(k-8)*((s-3*u)*(1+ν m*max (18-k) 0/k)+(ν m*min 9 (k-9)/k)*q) = _
  rw [hd₁,hθ,hd,ht₁]
  field_simp
  ring

namespace Vertex
variable {Δ s : ℝ} {m : ℕ}

theorem dest_le (x : Vertex Δ m s) (hm : 12 ≤ m) (n : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    Dw Δ m n s q ≤ D m s (1/(m:ℝ)) q := by
  let t := 1/(m:ℝ)
  let u := 1/Δ
  let k := (m:ℝ)+1
  have hm' : (12:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have ht : 0 < t := one_div_pos.mpr hp
  have hu : 0 < u := one_div_pos.mpr x.pos
  have he : (m:ℝ)*t = 1 := mul_div_cancel₀ _ hp.ne'
  have he' : Δ*u = 1 := mul_div_cancel₀ _ x.pos.ne'
  have hu' : (1-s)*t = u := x.u_eq (by omega)
  have hH : (1-s)*(1+t) = k*u := by
    dsimp [k]
    rw [x.eqn]
    linarith only [hu',congrArg (fun r => r*(1-s)) he']
  have hd : 0 < d t := d_pos _ ((div_le_iff₀ hp).mpr (by linarith))
  have hlam : 0 ≤ lam m s := by unfold lam; split <;> (try split) <;> norm_num
  have hwm : u*weight Δ (lam m s) m = 9*u+lam m s*(β s-11*u) := by
    unfold weight bWeight
    rw [max_eq_left (by linarith : (0:ℝ) ≤ m-2),
      min_eq_right (by linarith : (9:ℝ) ≤ m-2),x.ell_scaled hm]
    change u * (9 + lam m s * (Δ * (β s - 11*u))) = _
    linarith only [congrArg (fun r => r*(lam m s*(β s-11*u))) he']
  have hwn : u*weight Δ (lam m s) n ≤ 9*u+lam m s*(2/3-11*u) := by
    have hb : bWeight n ≤ 9 := min_le_right _ _
    have hl : ell Δ n ≤ 2*Δ/3-11 := min_le_right _ _
    have hw := mul_le_mul_of_nonneg_left (add_le_add hb (mul_le_mul_of_nonneg_left hl hlam)) hu.le
    unfold weight
    linarith only [hw,congrArg (fun r => r*lam m s) he']
  have hD : D m s t q =
      (s-2*u)*(k*u+16*ν m*u)+q*(20*u+lam m s*(β s+2/3-22*u))+
      (s-2*u)*((s-3*u)*(1+t+dk m t)+θ m t*q)/d t := by
    unfold D destN
    dsimp only
    rw [hu',hH,add_div,mul_div_cancel_left₀ _ hd.ne']
  change Dw Δ m n s q ≤ D m s t q
  rw [hD]
  unfold Dw
  dsimp only
  have hr := ratios m s t q u hm ht he
  dsimp only at hr
  change ((m:ℝ)+1)*(s-2*u)/_ * _ = _ at hr
  dsimp [u] at hr ⊢
  rw [hr]
  dsimp [u,k] at hwm hwn ⊢
  linarith only [mul_le_mul_of_nonneg_left hwn hq,congrArg (fun r => q*r) hwm]

theorem compare_exact (x : Vertex Δ m s) (n : ℕ) (q : ℝ) (hq : 1/Δ ≤ q) (hq' : q ≤ s-1/Δ) :
    Bu m < bm m s + ell Δ m *
      (Pw Δ m n s q + Q m s (1/(m:ℝ)) q (cap s) (T₂ (m-1))) +
      max (Δ-3*(Δ*s)) 0*(1-s) := by
  apply lt_of_lt_of_le (x.compare q hq hq')
  by_cases hm : 12 ≤ m
  · have hl : 0 ≤ ell Δ m := le_min (le_max_right _ _) (by linarith [x.large])
    have hlam : 0 ≤ lam m s := by unfold lam; split <;> (try split) <;> norm_num
    have hw := x.dest_le hm n q ((one_div_pos.mpr x.pos).le.trans hq)
    have hP : P m s (1/(m:ℝ)) q ≤ Pw Δ m n s q := by
      unfold P Pw
      linarith only [mul_le_mul_of_nonneg_left hw hlam]
    unfold pq
    linarith only [mul_le_mul_of_nonneg_left hP hl]
  · have hm' : (m:ℝ) ≤ 11 := by exact_mod_cast (show m ≤ 11 by omega)
    have hl : ell Δ m = 0 := by
      unfold ell
      rw [max_eq_right (by linarith : (m:ℝ)-11 ≤ 0)]
      exact min_eq_left (by linarith [x.large])
    rw [hl,zero_mul,zero_mul]

end Vertex
end
end V6.Uniform
