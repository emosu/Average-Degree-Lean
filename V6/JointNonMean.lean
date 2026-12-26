import V6.JointNonCharge

/-! Expectation bound for the nonregular incidence injection. After
changing variables separately for each fixed (i,g), the whole local
budget at a recovered destination can be charged to a single missing
inside color of a neighbor of y. -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} {D : ℕ} {P Q B : Color V D} {x y z u v w t : V}
  {R I H : Finset (Fin D)} {a g c d i j b : Fin D}

namespace Image
open Real Loss
variable [Fintype V] {G : Graph V}

theorem reorder (h : P.Blank x y) (W : Color V D → V → Fin D → ℝ) :
    (∑ Q : Space P x y, ∑ i ∈ P.missing x, ∑ g, ∑ u ∈ P.allNbr x y y,
      charge W (Q.val.sweep x i g) x y i g u) =
    (∑ Q : Space P x y, ∑ i ∈ P.missing x, ∑ g, ∑ u ∈ P.allNbr x y y,
      charge W Q.val x y i g u) := by
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun g _ => Equiv.sum_comp (perm h (mem_missing.mp hi) g)
    (fun Q => ∑ u ∈ P.allNbr x y y, charge W Q.val x y i g u)

theorem local_budget (W : Color V D → V → Fin D → ℝ) (Q : Space P x y) (K : ℝ)
    (cap : ∀ v, (∑ g, W Q.val v g) ≤ K) :
    (∑ i ∈ P.missing x, ∑ g, ∑ u ∈ P.allNbr x y y, charge W Q.val x y i g u) ≤
      K * (∑ i ∈ P.missing x, Q.val.missesOn (P.allNbr x y y) i) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  unfold charge missesOn
  simp only [sum_ite_irrel,sum_const_zero]
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ K (fun _ _ => cap _)).trans_eq ?_
  rw [nsmul_eq_mul,mul_comm]

theorem expectation (h : P.Blank x y) (hd : 2 ≤ D)
    (graph : ∀ v w, P.aug x y v w ↔ G.adj v w)
    (good : (∑ v ∈ G.N y, (G.p D v:ℝ)) ≤ (D:ℝ)*log D)
    (R : Finset (Fin D)) (E : Space P x y → Finset (V × Fin D))
    (wgt : Space P x y → V × Fin D → ℝ) (W : Color V D → V → Fin D → ℝ)
    (K : ℝ) (kp : 0 ≤ K)
    (pos : ∀ Q : Space P x y, ∀ v g, 0 ≤ W Q.val v g)
    (cap : ∀ Q : Space P x y, ∀ v, (∑ g, W Q.val v g) ≤ K)
    (send : ∀ Q, ∀ p ∈ E Q, ∃ u a i, Nonregular Q.val x y u p.1 R a p.2 i ∧
      wgt Q p ≤ W (Q.val.sweep x i p.2) p.1 p.2) :
    mean (fun Q => ∑ p ∈ E Q, wgt Q p) ≤
      K * (((P.missing x).card:ℝ)*(log D + 13*√(D:ℝ))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (forced_inside_graph h hd graph good) kp)
  unfold mean
  rw [← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have s := sum_le_sum (s := univ) (fun Q _ => point h Q pos (send Q))
  rw [reorder h W] at s
  exact s.trans (sum_le_sum fun Q _ => local_budget W Q K (cap Q))

end Image
end
end V6.Joint