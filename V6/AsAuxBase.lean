import V6.AsUpperShift
import V6.AsChoice
import V6.AsCrossCap

/-! The intermediate contribution of vertices of deficiencies three to twelve. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {G : Graph V} {D : ℕ} {x y z : V}
    {P : Color V D} {e : Fin D} {I : Finset (Fin D)} {ε : ℝ}


def N (G : Graph V) (D : ℕ) (c : ∀ x, Choice G D x ε) (y : V) :=
  ∑ x, if y ∈ (c x).X then R G D x / D else 0

def b₀ (G : Graph V) (D : ℕ) (x : V) := min (G.p D x:ℝ) 12
def auxF (G : Graph V) (D : ℕ) (x : V) := Weights.F (G.p D x)

theorem N_nn (G : Graph V) (D : ℕ) (c : ∀ x, Choice G D x ε) (y : V) :
    0 ≤ N G D c y :=
  sum_nonneg fun x _ => ite_nonneg (div_nonneg (R_nonneg G D x) (Nat.cast_nonneg _)) le_rfl

theorem N_le (_h : G.Critical D) (c : ∀ x, Choice G D x ε) (y : V) :
    N G D c y ≤ T G D (R G D) y := by
  rw [T,sum_div,Graph.N,sum_filter]
  refine sum_le_sum fun x _ => ?_
  by_cases m : y ∈ (c x).X
  · rw [if_pos m,if_pos (G.symm (mem_N.mp ((c x).sub m)))]
  rw [if_neg m]
  exact ite_nonneg (div_nonneg (R_nonneg G D x) (Nat.cast_nonneg _)) le_rfl

theorem N_sum (G : Graph V) (D : ℕ) (c : ∀ x, Choice G D x ε) (f : V → ℝ) :
    (∑ y, N G D c y * f y) = ∑ x, R G D x * ((∑ y ∈ (c x).X, f y)/D) := by
  simp only [N,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,div_mul_eq_mul_div,mul_div_assoc]

namespace Aux
theorem constants :
    0 ≤ Weights.σ ∧ Weights.σ ≤ 1 ∧ 0 ≤ Weights.H ∧ Weights.H ≤ 2 := by
  norm_num [Weights.σ,Weights.H]

theorem F_bounds (G : Graph V) (D : ℕ) (x : V) :
    0 ≤ auxF G D x ∧ auxF G D x ≤ Weights.σ * b₀ G D x ∧ auxF G D x ≤ Weights.H := by
  obtain ⟨p,_,_,h,r,_⟩ := Weights.common_weights (G.p D x)
  exact ⟨add_nonneg (mul_nonneg (by norm_num) p) (mul_nonneg (by norm_num) r),
    h.trans (min_le_left _ _),h.trans (min_le_right _ _)⟩

theorem R_bounds (G : Graph V) (D : ℕ) (x : V) :
    R G D x ≤ 11/12 * b₀ G D x ∧ R G D x ≤ G.p D x ∧ R G D x ≤ 11 := by
  have h := (Weights.common_weights (G.p D x)).2.2.2.2.2.1
  change R G D x ≤ 11/12 * min (G.p D x:ℝ) 12 at h
  exact ⟨h,h.trans ((mul_le_of_le_one_left (by positivity) (by norm_num)).trans (min_le_left _ _)),
    h.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by norm_num))⟩

theorem sum_R (h : G.Critical D) : (∑ x, R G D x) ≤ 12*Fintype.card V :=
  (sum_le_sum (s:=univ) fun x _ => (R_bounds G D x).2.1).trans (sum_deficit h)

theorem b₀_range (hd : 20 ≤ D) (G : Graph V) (x : V) :
    0 ≤ b₀ G D x ∧ b₀ G D x ≤ L₀ G D x ∧ b₀ G D x ≤ 12 := by
  have d : (20:ℝ) ≤ D := by exact_mod_cast hd
  exact ⟨le_min (Nat.cast_nonneg _) (by norm_num),min_le_min le_rfl (by linarith),
    min_le_right _ _⟩

theorem q_unit (h : G.Critical D) (c : Choice G D x ε) : c.q ≤ 1 := by
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  exact c.bounds.2.trans ((div_le_one dp).mpr (Nat.cast_le.mpr (h.cap x)))

end Aux

end
end V6.Asym
