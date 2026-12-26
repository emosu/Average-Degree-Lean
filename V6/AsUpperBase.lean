import V6.UniYBase
import V6.VertexWeights

/-! The two squares and normalized neighbor operator of Section 6. -/
namespace V6.Asym
open Graph Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {G : Graph V} {D M : ℕ} {x : V}


abbrev T (G : Graph V) (D : ℕ) (f : V → ℝ) (x : V) :=
  (∑ t ∈ G.N x, f t)/(D:ℝ)

def D1 (m : ℕ) := max (6/25:ℝ) (99/100 - 1/20*m)

def D' (G : Graph V) (D : ℕ) (x : V) :=
  D1 (G.p D x) - 6/25*T G D (fun t => Weights.I (G.p D t)) x

def front (G : Graph V) (D : ℕ) (P M : V → ℝ) :=
  Uni.energy (fun x => Weights.W (G.p D x)) P + Uni.energy (D' G D) M

def score (G : Graph V) (D M : ℕ) (q : V → ℝ) (x : V) :=
  Weights.S D M (G.p D x) ((G.deg x:ℝ)/D) (q x)

theorem T_adjoint (G : Graph V) (D : ℕ) (f g : V → ℝ) :
    (∑ x, f x * T G D g x) = ∑ x, T G D f x * g x := by
  unfold T
  simp only [← mul_div_assoc,div_mul_eq_mul_div,← sum_div,mul_sum,sum_mul,N,sum_filter]
  rw [sum_comm]
  refine congrArg (· / (D:ℝ)) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  by_cases h : G.adj x y
  · simp [h,G.symm h]
  simp [h,mt G.symm h]

theorem T_const (G : Graph V) (D : ℕ) (b : ℝ) (x : V) :
    T G D (fun _ => b) x = (G.deg x:ℝ)*b/D := by
  rw [T,sum_const,nsmul_eq_mul,deg]

theorem T_mono (G : Graph V) (D : ℕ) {f g : V → ℝ}
    (h : ∀ y, f y ≤ g y) (x : V) : T G D f x ≤ T G D g x :=
  div_le_div_of_nonneg_right (sum_le_sum (fun y _ => h y)) (Nat.cast_nonneg _)

theorem T_add (G : Graph V) (D : ℕ) (f g : V → ℝ) (x : V) :
    T G D (fun y => f y + g y) x = T G D f x + T G D g x := by
  simp only [T,sum_add_distrib,add_div]

theorem T_smul (G : Graph V) (D : ℕ) (a : ℝ) (f : V → ℝ) (x : V) :
    T G D (fun y => a*f y) x = a*T G D f x := by
  simp only [T,← mul_sum,mul_div_assoc]

theorem T_twice (G : Graph V) (D : ℕ) (f : V → ℝ) (x : V) :
    T G D (T G D f) x = DCount.T2 G D f x := by
  simp only [T,DCount.T2,← sum_div,div_div,sq]

end
end V6.Asym
