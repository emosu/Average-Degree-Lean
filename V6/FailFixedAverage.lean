import V6.FailPairPrefix
import V6.FailPairFixed
import V6.FailVariationBound
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]
variable {G : Graph V} {S : Finset V} {R : Fin D → V → Finset (V × V)}

theorem fixed_average {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (X Z U T F E L R : Ω → ℝ) {r b ω η : ℝ} (bp : 0 ≤ b)
    (cost : ∀ q, r*X q ≤ (1-ω)*Z q + L q + b*R q +
        (Z q*T q + b*(T q - F q) - E q))
    (rows : mean R ≤ mean (fun q => 1-T q))
    (table : mean L ≤ mean (fun q => U q*(1-T q)+E q))
    (mon : ∀ q, Z q ≤ U q) (tp : ∀ q, 0 ≤ T q)
    (drop : mean U ≤ mean Z + η) :
    r*mean X ≤ (2-ω)*mean Z + b - b*mean F + η := by
  have pos : 0 < (Fintype.card Ω:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have a := sum_le_sum (s:=univ) fun q _ => cost q
  have v := sum_le_sum (s:=univ) fun q _ => mul_le_mul_of_nonneg_right (mon q) (tp q)
  unfold mean at rows table drop ⊢
  rw [div_le_div_iff_of_pos_right pos] at rows table
  rw [div_le_iff₀ pos, add_mul,div_mul_cancel₀ _ pos.ne'] at drop
  simp only [mul_sub,mul_add,mul_one, sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul] at a rows table
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ pos,
    add_mul,sub_mul,add_mul,div_mul_cancel₀ _ pos.ne',div_mul_cancel₀ _ pos.ne']
  linarith only [a,v,mul_le_mul_of_nonneg_left rows bp,table,drop]

theorem mean_div {Ω : Type} [Fintype Ω] (f : Ω → ℝ) (d : ℝ) :
    mean (fun q => f q/d) = mean f/d := by
  unfold mean
  rw [← Finset.sum_div,div_right_comm]

theorem mean_diff {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    mean (fun q => 1-f q) = 1-mean f := by
  have pos : 0 < (Fintype.card Ω:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold mean
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_div,div_self pos.ne']

theorem link_nonneg (hm : 2 ≤ I.card) (P : Color V D) (x : V) (A : Finset (Fin D)) :
    0 ≤ C (restrictedRecord P x A I) := by
  have h : 2 ≤ Fintype.card I := by rwa [Fintype.card_coe]
  rw [C_sum]
  apply sum_nonneg
  intro ξ _
  rw [← pairMean_unif h 0]
  exact pairMean_mono h (fun i j _ => linked_nonneg _ i j)

end
end V6.FailWalk