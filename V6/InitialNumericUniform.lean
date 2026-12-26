import V6.InitialNumeric
import V6.RootGain

/-! Exact separation of the explicit remaining-test terms inside the
two constants used for the vertex comparison. -/
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P : Color V D}
  {x y z : V} {e : Fin D} {F : Finset (Fin D)} {α β : ℝ}

def NZ (m : ℕ) (s t q : ℝ) :=
  Uniform.numN (Uniform.early m) s t q (Uniform.T₁ (m-1)) (Uniform.T₂ (m-1)) /
    Uniform.denN (Uniform.early m) t

private def markA (s t : ℝ) :=
  let u := (1-s)*t
  let r := s-2*u
  (1-6*t)*((2/3-11*u)*(1+r)+s*(2/3-11*u)+2/3*u)+2*(1+t)*s*u

private def markN (m : ℕ) (s t : ℝ) :=
  let u := (1-s)*t
  let H := (1-s)*(1+t)
  let r := s-2*u
  let f := (1-2*u)*(1-3*u)
  8*(1-t)*r*((1-t)*f+H^2*(12*t*(1-3*t)+2*t*(1-t))+
    H*(s-3*u)*(6*Uniform.T₂ m*t*(1-t)+6*t)*(1-3*t)+(1+t)*(1-3*t)*H*(1-2*u))

def NM (m : ℕ) (s t : ℝ) :=
  markN m s t / ((1-3*t)*((1-s)*(1+t))*Uniform.markSigma t)

private theorem part_X (B E R N c d : ℝ) (hc : c ≠ 0) (hd : d ≠ 0) :
    (d*(B*E+c*R)+c*N)/(c*d) = B/c*E+R+N/d := by
  field_simp
  ring

private theorem part_M (A H R u N c d p : ℝ)
    (hh : H ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hp : p ≠ 0) :
    (A*H*d*p+R*u*d*c*p+c*N)/(c*d*H*p) = A/c+R*u/H+N/(d*H*p) := by
  field_simp
  ring

theorem split_X (m : ℕ) (s t q α : ℝ) (ht : t ≤ 1/12) :
    Uniform.X m s t q α (Uniform.T₂ (m-1)) =
      Uniform.exclN s t (Uniform.β s) α / Uniform.d t * (1-q) +
        ((2*(α-10*((1-s)*t))+1/4)*(s-q-(1-s)*t)+(s-2*((1-s)*t))*((1-s)*t)) +
        NZ m s t q := by
  exact part_X _ _ _ _ _ _ (Uniform.d_pos _ ht).ne'
    (Uniform.den_pos (Uniform.early m) _ ht).ne'

private theorem split_M (m : ℕ) (s t : ℝ)
    (hs : s ≤ 1/3) (ht : 0 < t) (ht' : t ≤ 1/12) :
    Uniform.JM m s t =
      markA s t/(1-6*t) + (s-2*((1-s)*t))*((1-s)*t)/((1-s)*(1+t)) + NM m s t := by
  have hp : 0 < Uniform.markSigma t := by
    unfold Uniform.markSigma
    linarith [sq_nonneg t]
  have hh : 0 < (1-s)*(1+t) := mul_pos (by linarith) (by linarith)
  exact part_M (markA s t) _ (s-2*((1-s)*t)) ((1-s)*t) (markN m s t) (1-6*t)
    (1-3*t) _ hh.ne' (by linarith) (by linarith) hp.ne'

private theorem ratio (m j : ℝ) (hm : 0 < m) :
    2*(m+1)/(m+1-j-6) = 2*(1+1/m)/(1-(j+5)*(1/m)) := by
  have eq : 1-(j+5)*(1/m) = (m+1-j-6)/m := by field_simp; ring
  have eq' : 1+1/m = (m+1)/m := by field_simp
  rw [eq,eq',← mul_div_assoc,div_div_div_cancel_right₀ hm.ne']

private theorem separate_A (a b c d : ℝ) (hd : 0 < d) :
    (d*a+b*c)/d = a+b/d*c := by
  field_simp
  ring

theorem A_Z (D d m : ℕ) (α : ℝ) (hd : 0 < D) (hm : 12 ≤ m)
    (sum : m + d = D) :
    Uniform.exclN ((d:ℝ)/D) (1/(m:ℝ)) (Uniform.β ((d:ℝ)/D)) α /
      Uniform.d (1/(m:ℝ)) = A D d (m+1) 2 α := by
  have d0 : (0:ℝ) < D := Nat.cast_pos.mpr hd
  have m0 : (12:ℝ) ≤ m := by exact_mod_cast hm
  have m1 : (0:ℝ) < m := by linarith
  have dm : (m:ℝ) + d = D := by exact_mod_cast sum
  have u : (1-(d:ℝ)/D)*(1/(m:ℝ)) = 1/(D:ℝ) := by
    field_simp
    rw [show (D:ℝ)-d=m by linarith]
    ring
  have ht : 1/(m:ℝ) ≤ 1/12 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num) m0)
  have r := ratio (m:ℝ) 2 m1
  norm_num only [show (2:ℝ)+5=7 by norm_num] at r
  unfold Uniform.exclN Uniform.β A
  dsimp only
  rw [u,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,r,
    mul_assoc (2*(1+1/(m:ℝ))) ((d:ℝ)/D),separate_A _ _ _ _ (Uniform.d_pos _ ht)]
  unfold Uniform.d
  ring

theorem JM_eq (D d m : ℕ) (hd : 0 < D) (hm : 12 ≤ m)
    (sum : m + d = D) (hs : (d:ℝ)/D ≤ 1/3) :
    Uniform.JM m ((d:ℝ)/D) (1/(m:ℝ)) =
      A D d (m+1) 1 (2/3) + ((d:ℝ)/D - 2*(1/(D:ℝ)))*(1/(D:ℝ)) / (((m+1:ℕ):ℝ)/D) +
      NM m ((d:ℝ)/D) (1/(m:ℝ)) := by
  have d0 : (0:ℝ) < D := Nat.cast_pos.mpr hd
  have m0 : (12:ℝ) ≤ m := by exact_mod_cast hm
  have m1 : (0:ℝ) < m := by linarith
  have dm : (m:ℝ) + d = D := by exact_mod_cast sum
  have u : (1-(d:ℝ)/D)*(1/(m:ℝ)) = 1/(D:ℝ) := by
    field_simp
    rw [show (D:ℝ)-d=m by linarith]
    ring
  have H : (1-(d:ℝ)/D)*(1+1/(m:ℝ)) = (((m+1:ℕ):ℝ)/D) := by
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    rw [show (D:ℝ)-d=m by linarith]
    ring
  have ht : 1/(m:ℝ) ≤ 1/12 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num) m0)
  have r := ratio (m:ℝ) 1 m1
  rw [show (1:ℝ)+5=6 by norm_num] at r
  rw [split_M m _ _ hs (by positivity) ht,u,H]
  congr 2
  unfold markA A
  dsimp only
  rw [u,Nat.cast_add,Nat.cast_one,r,min_eq_right (by linarith : (2:ℝ)/3 ≤ 1-(d:ℝ)/D),
    mul_assoc (2*(1+1/(m:ℝ))) ((d:ℝ)/D),separate_A _ _ _ _ (by linarith : 0 < 1-6*(1/(m:ℝ)))]
  ring

end
end V6.DCount.Initial
