import V6.JointDropRow

/-! Aggregate cost of omitted edge colors in the two regimes in Lemma 6.3. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t v u : V} {d h e : Fin D} {E : Finset (V × V)}
variable {fixed : Bool} {I : Finset (Fin D)} {l : ℕ}

theorem drop_one (b : Frame G P x y) (hd : 1 < D) (hle : (Real.log D)^2 ≤ 2*(D:ℝ)/3)
    (e h : Fin D) (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) :
    (∑ v ∈ primed G P x y e fixed I l,
      ∑ t ∈ (G.N v).erase x, if P.edge v t h then L₀ G D t else 0) ≤
    (Real.log D)^2 * G.deg x + Yraw G P x y e fixed I l / Real.log D +
      omitWeight G P x (sparseV G D x y) (largeT G D x) h := by
  have sub : primed G P x y e fixed I l ⊆ (G.N x).erase y := primed_subset_erase b
  have pre := sum_le_sum fun v mv => drop_row hd hle (sub mv) P h
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,← sum_filter] at pre
  refine pre.trans (add_le_add (add_le_add ?_ le_rfl) ?_)
  · rw [mul_comm _ (G.deg x:ℝ)]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (sub.trans (erase_subset _ _)))) (sq_nonneg _)
  · refine sum_le_sum_of_subset_of_nonneg (fun v mv => (mem_filter.mp mv).2) ?_
    exact fun v _ _ => sum_nonneg fun t _ => ite_nonneg (Nat.cast_nonneg _) le_rfl

theorem drop_bound (b : Frame G P x y) (hd : 1 < D) (hle : (Real.log D)^2 ≤ 2*(D:ℝ)/3)
    (e : Fin D) (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) :
    dropWeight G P x y e fixed I l ≤
      ((dropColors P x e fixed).card:ℝ)*(Real.log D)^2*G.deg x +
      ((dropColors P x e fixed).card:ℝ)/Real.log D * Yraw G P x y e fixed I l +
      sparseEdgeError G P x y e fixed := by
  rw [drop_expand]
  have pre := sum_le_sum (s := dropColors P x e fixed) fun h _ =>
    drop_one b hd hle e h fixed I l
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add,← mul_assoc,
    ← mul_div_assoc,← div_mul_eq_mul_div] at pre
  exact pre

end
end V6.Joint
