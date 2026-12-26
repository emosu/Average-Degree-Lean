import V6.JointCost

/-! Uniform control outside a single exceptional set of colorings.
Every charge used here is computed before choosing the terminal weights. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t v u : V} {d h e : Fin D} {E : Finset (V × V)}
variable {fixed : Bool} {I : Finset (Fin D)} {l : ℕ}

theorem firstError_nonneg (G : Graph V) (P : Color V D) (x y : V)
    (e : Fin D) (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) :
    0 ≤ firstError G P x y e fixed I l := by
  unfold firstError fixedOmissions
  exact ite_nonneg (add_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem Yraw_nonneg (G : Graph V) (P : Color V D) (x y : V)
    (e : Fin D) (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) :
    0 ≤ Yraw G P x y e fixed I l := by
  unfold Yraw
  exact sum_nonneg fun _ _ => sum_nonneg fun t _ => L₀_nonneg G D t

theorem costError_nonneg (G : Graph V)
    (p : Plan P x y e fixed I l (primed G P x y e fixed I l)) : 0 ≤ costError G p := by
  unfold costError
  refine add_nonneg (add_nonneg ?_ (nonCost_nonneg G P x y e fixed I l)) ?_
  · unfold dropWeight
    exact sum_nonneg fun _ _ => sum_nonneg fun t _ => ite_nonneg (L₀_nonneg G D t) le_rfl
  · unfold labelBill Plan.atEnd
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      ite_nonneg (Nat.cast_nonneg _) le_rfl

theorem mean_bootstrap (Ω : Type) [Fintype Ω] [Nonempty Ω]
    (Y E : Ω → ℝ) (R B : ℝ) (u : ∀ q, Y q / R ≤ B + E q / R) :
    mean Y / R ≤ B + mean E / R := by
  have hp : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have pre := div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) fun q _ => u q) hp.le
  rw [← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div,
    add_div,mul_div_cancel_left₀ _ hp.ne',div_right_comm _ R,div_right_comm _ R] at pre
  exact pre

theorem exceptional {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (F E : Ω → ℝ) {d D B δ ε : ℝ} (hd : 0 < d) (hD : 0 < D)
    (hb : 0 ≤ B) (ht : 0 < δ) (hf : ∀ q, 0 ≤ F q) (he : ∀ q, 0 ≤ E q)
    (hm : mean F / d + mean E / (d*D) + B/D ≤ ε*δ) :
    ∃ S : Finset Ω, ((univ \ S).card:ℝ) / Fintype.card Ω ≤ ε ∧
      ∀ q ∈ S, F q/d+E q/(d*D)+B/D ≤ δ := by
  let W (q : Ω) := F q/d+E q/(d*D)+B/D
  let S := univ.filter fun q => W q ≤ δ
  have hp : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have pos (q : Ω) : 0 ≤ W q := add_nonneg
    (add_nonneg (div_nonneg (hf q) hd.le) (div_nonneg (he q) (mul_pos hd hD).le))
    (div_nonneg hb hD.le)
  refine ⟨S,?_,fun q hq => (mem_filter.mp hq).2⟩
  have bound : ((univ \ S).card:ℝ)*δ ≤ ∑ q, W q := by
    calc
      _ = ∑ _q ∈ univ \ S, δ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ q ∈ univ \ S, W q := sum_le_sum fun q hq =>
        le_of_not_ge fun h => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨mem_univ q,h⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => pos q)
  have avg : mean W ≤ ε*δ := by
    unfold mean W
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div,
      ← sum_div,add_div,add_div,mul_div_cancel_left₀ _ hp.ne',div_right_comm _ d,
      div_right_comm _ (d*D)]
    exact hm
  apply le_of_mul_le_mul_right _ ht
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right bound hp.le).trans avg

end
end V6.Joint
