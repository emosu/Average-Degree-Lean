import V6.JointDropBase

/-! A sparse row pays full defect only for large terminals. On dense rows
the contribution of a single color is absorbed by the truncated row sum. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t v u : V} {d h e : Fin D} {E : Finset (V × V)}
variable {fixed : Bool} {I : Finset (Fin D)} {l : ℕ}

theorem dense_row (hd : 1 < D) (hle : (Real.log D)^2 ≤ 2*(D:ℝ)/3)
    (dense : (D:ℝ)/Real.log D < ((G.N v ∩ largeT G D x).card:ℝ)) :
    (D:ℝ) ≤ (∑ t ∈ (G.N v).erase x, L₀ G D t)/Real.log D := by
  have hl := Real.log_pos (show (1:ℝ) < D by exact_mod_cast hd)
  have sub : G.N v ∩ largeT G D x ⊆ (G.N v).erase x := by
    intro t ht
    obtain ⟨htv,htx⟩ := mem_inter.mp ht
    exact mem_erase.mpr ⟨(mem_filter.mp htx).2.1,htv⟩
  apply (le_div_iff₀ hl).mpr
  calc
    _ ≤ ((G.N v ∩ largeT G D x).card:ℝ) * Real.log D * Real.log D :=
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ hl).mp dense).le hl.le
    _ = ∑ _t ∈ G.N v ∩ largeT G D x, (Real.log D)^2 := by
      rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
    _ ≤ ∑ t ∈ G.N v ∩ largeT G D x, L₀ G D t := by
      exact sum_le_sum fun t ht => le_min (mem_filter.mp (mem_inter.mp ht).2).2.2 hle
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => L₀_nonneg G D t)

theorem sparse_row (G : Graph V) (P : Color V D) (v x : V) (h : Fin D) :
    (∑ t ∈ (G.N v).erase x, if P.edge v t h then L₀ G D t else 0) ≤
    (Real.log D)^2 +
      ∑ t ∈ G.N v ∩ (largeT G D x).erase x, if P.edge v t h then (G.p D t:ℝ) else 0 := by
  have large : G.N v ∩ (largeT G D x).erase x =
      ((G.N v).erase x).filter (· ∈ largeT G D x) := by
    ext t
    simp only [mem_inter,mem_filter,mem_erase,and_assoc,and_left_comm,and_comm]
  rw [large,sum_filter]
  have sm := row_edge_le P v h ((G.N v).erase x) (fun _ => (Real.log D)^2)
    (sq_nonneg (Real.log D)) (fun _ _ => le_rfl)
  refine le_trans ?_ (add_le_add sm le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  by_cases ev : P.edge v t h
  · simp only [if_pos ev]
    by_cases bg : t ∈ largeT G D x
    · rw [if_pos bg]
      exact (min_le_left _ _).trans (le_add_of_nonneg_left (sq_nonneg _))
    rw [if_neg bg,add_zero]
    exact (min_le_left _ _).trans (le_of_not_ge fun big =>
      bg (mem_filter.mpr ⟨mem_univ _,(mem_erase.mp ht).1,big⟩))
  · simp [ev]

theorem drop_row (hd : 1 < D) (hle : (Real.log D)^2 ≤ 2*(D:ℝ)/3)
    (hv : v ∈ (G.N x).erase y) (P : Color V D) (h : Fin D) :
    (∑ t ∈ (G.N v).erase x, if P.edge v t h then L₀ G D t else 0) ≤
      (Real.log D)^2 + (∑ t ∈ (G.N v).erase x, L₀ G D t)/Real.log D +
      if v ∈ sparseV G D x y then
        ∑ t ∈ G.N v ∩ (largeT G D x).erase x, if P.edge v t h then (G.p D t:ℝ) else 0
      else 0 := by
  by_cases m : v ∈ sparseV G D x y
  · rw [if_pos m]
    have hl := Real.log_pos (show (1:ℝ) < D by exact_mod_cast hd)
    exact (sparse_row G P v x h).trans (add_le_add
      (le_add_of_nonneg_right (div_nonneg (sum_nonneg fun t _ => L₀_nonneg G D t) hl.le)) le_rfl)
  rw [if_neg m,add_zero]
  have dense : (D:ℝ)/Real.log D < ((G.N v ∩ largeT G D x).card:ℝ) :=
    lt_of_not_ge fun le => m (mem_filter.mpr ⟨hv,le⟩)
  exact (row_edge_le P v h _ _ (Nat.cast_nonneg D) (fun t _ => L₀_le _ _ _)).trans
    ((dense_row hd hle dense).trans (le_add_of_nonneg_left (sq_nonneg _)))

end
end V6.Joint
