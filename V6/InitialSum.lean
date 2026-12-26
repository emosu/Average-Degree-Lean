import V6.InitialCells
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {l : V → ℝ} {B : ℝ}

def rows (G : Graph V) (P : Color V D) (z : V) (F : Finset (Fin D)) :=
  G.N z \ painted P z F

def remain (G : Graph V) (P : Color V D) (x y z : V) (a e : Fin D)
    (F : Finset (Fin D)) (l : V → ℝ) :=
  ∑ w ∈ rows G P z F, ∑ t ∈ cells G P x y z w a e F, l t

theorem exclusions (h : G.Critical D) (hd : 12 ≤ D)
    (f : Frame G P x y) (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ B)
    (cap : ∀ t, l t ≤ max ((G.p D t:ℝ)-11) 0)
    (z : V) (a e : Fin D) (F : Finset (Fin D)) :
    (∑ w ∈ G.N z, ∑ t ∈ G.N w, l t) ≤ remain G P x y z a e F l +
      (G.deg x:ℝ)*l x + D * (G.p D z:ℝ) + (D:ℝ)*(F.card*B) + (if x ∈ rows G P z F then 3*B else 0) +
      ((F \ P.missing z).card:ℝ) * (((D:ℝ)-12)^2/4) := by
  let U := rows G P z F
  let R := G.N z ∩ painted P z F
  have hB := (pos x).trans (ub x)
  have hc : (U.card:ℝ) ≤ D :=
    Nat.cast_le.mpr ((card_le_card sdiff_subset).trans (h.cap z))
  have er : ∑ w ∈ R, ∑ t ∈ G.N w, l t ≤
      ((F \ P.missing z).card:ℝ) * (((D:ℝ)-12)^2/4) := by
    refine (sum_le_card_nsmul R _ _ (fun w _ => ellrow h hd cap w)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans (painted_bound _ _ _))) (by positivity)
  have sr : (∑ w ∈ U, ∑ t ∈ G.N w, l t) ≤ remain G P x y z a e F l +
      (G.deg x:ℝ)*l x + D * (G.p D z:ℝ) + (D:ℝ)*(F.card*B) + (if x ∈ U then 3*B else 0) := by
    have q := sum_le_sum (s := U) (fun w _ => row f pos ub z w a e F)
    simp only [sum_add_distrib] at q
    refine q.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_) ?_)
    · rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pos x)
      exact Nat.cast_le.mpr (card_le_card fun w hp => (mem_filter.mp hp).2)
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul hc ((cap z).trans (max_le (by linarith) (by positivity))) (pos z) (by positivity)
    · rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    · rw [onepay U x (fun _ => 3*B)]
  have sr₀ : U ⊆ G.N z := sdiff_subset
  have eq : G.N z \ U = R := by
    ext w
    simp [U,rows,R]
  rw [← sum_sdiff sr₀,eq,add_comm]
  exact add_le_add sr er


end
end V6.DCount.Initial
