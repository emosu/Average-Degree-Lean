import V6.JointPaletteSmall

/-! Expected label bill at small terminals, allowing arbitrary
admissible plans depending on the coloring. -/
namespace V6.Joint
open Color Graph Graph.Chain Real Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] {D l : ℕ} {G : Graph V} {P : Color V D} {x y u v w t : V}
  {I K : Finset (Fin D)} {g e : Fin D} {fixed : Bool} {X : Finset V}


namespace Plan

omit [Fintype V] in
theorem drop_eq (Q : Space P x y) (e : Fin D) (fixed : Bool) :
    dropColors Q.val x e fixed = dropColors P x e fixed := by
  have mx : Q.val.missing x = P.missing x := by
    ext i
    simp only [mem_missing,Q.property.2.1]
  simp only [dropColors,mx]

theorem vertex_mean (f : Frame G P x y) (hd : 2 ≤ D) (v : V) :
    mean (fun Q : Space P x y => Q.val.maxMiss (P.smallNbr x y v) hd + 1) ≤
      99*(log D)^2+1 := by
  apply le_trans _ (add_le_add (lemma_6_1_small f.B v hd) (le_refl (1:ℝ)))
  have hp : (0:ℝ) < Fintype.card (Space P x y) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [mean,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one,add_div,div_self hp.ne']
  exact le_rfl


end Plan

theorem plan_small_mean (f : Frame G P x y) (hd : 2 ≤ D)
    (plans : ∀ Q : Space P x y, Plan Q.val x y e fixed I l (primed G Q.val x y e fixed I l)) :
    mean (fun Q => (plans Q).small G) ≤
      (G.deg x:ℝ) * (((dropColors P x e fixed).card:ℝ)+1+
        (paletteSize fixed I l:ℝ)*(1+paletteSize fixed I l)) * (99*(log D)^2+1) := by
  let B := ((dropColors P x e fixed).card:ℝ)+1+
        (paletteSize fixed I l:ℝ)*(1+paletteSize fixed I l)
  have b := sum_le_sum (s:=G.N x) (fun v _ => Plan.vertex_mean f hd v)
  rw [sum_const,nsmul_eq_mul,← mean_finsum (G.N x) (fun Q : Space P x y =>
    fun v => Q.val.maxMiss (P.smallNbr x y v) hd + 1)] at b
  calc
    _ ≤ B * mean (fun Q : Space P x y =>
        ∑ v ∈ G.N x, (Q.val.maxMiss (P.smallNbr x y v) hd + 1)) := by
      unfold mean
      rw [← mul_div_assoc,mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun Q _ => ?_) (Nat.cast_nonneg _)
      have q := Plan.small_point f hd Q (plans Q)
        ((primed_subset_erase (f.transfer Q.property.1)).trans (erase_subset _ _))
      rw [Plan.drop_eq] at q
      exact q
    _ ≤ B * (((G.N x).card:ℝ)*(99*(log D)^2+1)) :=
      mul_le_mul_of_nonneg_left b (by unfold B; positivity)
    _ = _ := by unfold B Graph.deg; ring

end
end V6.Joint
