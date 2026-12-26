import V6.LateSweep
namespace V6.DCount.Late
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {k : ℕ}

open Loss
def score (P : Color V D) (x : V) (c : Fin D) (I : Finset (Fin D)) :=
  pairMean (fun i j : I => ((lost P x c i j).card:ℝ))

omit [Fintype V] in
theorem freq_count (P : Color V D) (x : V) (c : Fin D)
    (h : P.missing x = K) (hk : 2 ≤ K.card) (t : V) :
    Loss.d ↥K * freq (fun i : K => P.record x i c) t = N P x c t := by
  subst K
  have h₂ : 2 ≤ Fintype.card ↥(P.missing x) := by rwa [Fintype.card_coe]
  rw [freq_eq_card,mul_div_cancel₀ _ (lt_trans zero_lt_one (one_lt_d h₂)).ne']
  unfold N
  congr 1
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    exact ⟨⟨i,h₁⟩,mem_filter.mpr ⟨mem_univ _,h₂⟩,rfl⟩

theorem color_loss (h : P.Blank x y) (hk : 2 ≤ (P.missing x).card) (hc : ¬ P.miss x c) :
    mean (fun Q : Space P x y => score Q.val x c (P.missing x)) ≤
      mean (fun Q : Space P x y => 1 - ∑ t, Saving.pair (P.missing x).card (N Q.val x c t)) := by
  let K := P.missing x
  let ξ : Outside P x := ⟨c,hc⟩
  have hi : ∀ i ∈ K, P.miss x i := fun _ h => mem_missing.mp h
  have h₂ : 2 ≤ Fintype.card ↥K := by rw [Fintype.card_coe]; exact hk
  have app := lemma_2_2 h K hi hk ξ (fullTests P x y K) (fun _ => 1) (all_capacity _)
  refine le_trans ?_ (le_trans app (le_of_eq ?_))
  · unfold mean
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro Q _
    exact pairMean_mono h₂ (fun i j _ => lost_le h ξ Q hi i j)
  · congr 1
    funext Q
    rw [one_mul]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [freq_count Q.val x ξ (space_A Q) hk t]
    simp only [Loss.norm,Loss.d,Fintype.card_coe,K,ξ,Saving.pair]

theorem outside_loss (h : P.Blank x y) (hk : 2 ≤ (P.missing x).card) (e : Fin D)
    (hD : 0 < D) :
    mean (fun Q : Space P x y => ∑ c ∈ P.outside x e, score Q.val x c (P.missing x)) ≤
    mean (fun Q : Space P x y => ((P.outside x e).card : ℝ) -
      D * Saving.B Q.val x e (P.missing x).card) := by
  have app := sum_le_sum (s := P.outside x e) fun c hc =>
    color_loss h hk (mem_filter.mp hc).2.1
  unfold mean at *
  rw [← sum_div,← sum_div,sum_comm, sum_comm (s := P.outside x e)] at app
  refine app.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun Q _ => ?_
  rw [sum_sub_distrib, sum_const,nsmul_eq_mul,mul_one]
  simp only [Saving.B,space_O]
  rw [
    mul_div_cancel₀ _ (by exact_mod_cast hD.ne' : (D:ℝ) ≠ 0)]

end
end V6.DCount.Late
