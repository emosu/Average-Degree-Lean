import V6.Forced
import V6.Price
namespace V6.Color
open Row Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P Q R : Color V D} {x y w z v u : V}
    {a b i j η ξ : Fin D} {K F I : Finset (Fin D)}

variable {A : Finset (Fin D)} {W : V → Finset (Fin D)} {Z : Finset V} [Fintype V]

theorem Fails.fixed_mass (h : Fails P x y η true A I Z W) (hI : 0 < I.card)
    (g : ℕ → ℝ) (hg : ∀ p : ℕ, g p ≤ p) :
    ∑ z ∈ Z, g (D - P.deg x y z) ≤ ((P.forcedSet true A Z W).card : ℝ) +
      ∑ i ∈ A, P.missesOn (P.allNbr x y y) i := by
  have nei : Z ⊆ P.allNbr x y y := by
    intro z hz
    obtain ⟨a,he,_⟩ := h.atZ z hz
    exact mem_filter.mpr ⟨mem_univ _, .inl ⟨a,he⟩,
      fun eq => h.blank.empty ⟨_,eq ▸ P.symm he⟩,(adj_ne ⟨a,he⟩).symm⟩
  have row (z : V) (hz : z ∈ Z) :
      g (D - P.deg x y z) ≤ ((P.forcedAt true A W z).card : ℝ) +
        ∑ i ∈ A, if P.miss z i then (1:ℝ) else 0 := by
    obtain ⟨_,nx,ny⟩ := (mem_filter.mp (nei hz)).2
    refine le_trans (hg _) ?_
    have heq : A.filter (P.miss z) = P.missing z ∩ A := by
      ext l
      simp [mem_missing,and_comm]
    rw [← missing_card_other nx ny, ← sum_filter, heq, sum_const,nsmul_eq_mul,mul_one]
    simp only [forcedAt, if_true, ← Nat.cast_add,card_sdiff_add_card_inter]
    exact le_rfl
  have eq := h.count (by simpa using hI)
  rw [eq,Nat.cast_sum]
  refine le_trans (sum_le_sum row) ?_
  rw [sum_add_distrib,add_le_add_iff_left, sum_comm]
  apply sum_le_sum
  intro i _
  rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ nei))

open Loss Real

theorem price_le {β : ℝ} (hb : β ≤ 1) (n : ℕ) : price β n ≤ n := by
  unfold price
  split <;> first | positivity | linarith

/-- Fixed deficiencies. The displayed error is uniform over choices
of failures, witnesses and reserved colors, even when they vary with Q. -/
theorem fixed_bound (h : Blank P x y) (hd : 2 ≤ D)
    (good : (∑ v ∈ P.allNbr x y y, ((D - P.deg x y v : ℕ) : ℝ)) ≤ (D : ℝ)*log D)
    (g : ℕ → ℝ) (hg : ∀ p : ℕ, g p ≤ p)
    (I : Space P x y → Finset (Fin D))
    (Z : Space P x y → Finset V) (W : Space P x y → V → Finset (Fin D))
    (sz : ∀ Q, 0 < (I Q).card)
    (f : ∀ Q : Space P x y, Fails Q.val x y η true (P.missing x) (I Q) (Z Q) (W Q)) :
    mean (fun Q : Space P x y => ∑ z ∈ Z Q, g (D - P.deg x y z)) ≤
      mean (fun Q : Space P x y => ((Q.val.forcedSet true (P.missing x) (Z Q) (W Q)).card : ℝ))
      + ((P.missing x).card:ℝ)*(log D + 13*Real.sqrt D) := by
  have H := forced_inside_mean h hd good
  refine le_trans (mean_linear_bound _
    (fun Q : Space P x y => ((Q.val.forcedSet true (P.missing x) (Z Q) (W Q)).card : ℝ))
    (fun Q : Space P x y => ∑ i ∈ P.missing x, Q.val.missesOn (P.allNbr x y y) i)
    1 0 ?_) (by rw [one_mul,add_zero];exact add_le_add le_rfl H)
  intro Q
  have eq (v) : Q.val.aug x y v = P.aug x y v := by
    funext t
    simp [aug,Q.property.1]
  have eqd (v) : Q.val.deg x y v = P.deg x y v := by rw [deg,deg,eq]
  have eqn : Q.val.allNbr x y y = P.allNbr x y y := by simp only [allNbr,eq]
  simpa only [eqd,eqn,one_mul,add_zero] using (f Q).fixed_mass (sz Q) g hg

end
end V6.Color
