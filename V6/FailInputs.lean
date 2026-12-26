import V6.InitialNumericFinal
import V6.RetainDispatchSets
import V6.LateBound
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {l : V → ℝ} {B : ℝ}
open Row Row.Retain
variable {β : Fin D} {U : Finset (Fin D)}

open Loss
theorem choices_Z (f : Frame G P x y) (he : P.miss y e)
    (Q : Space P x y) (z : V) (hz : z ∈ Z Q.val x y e) :
    (P.missing x).card - 2 ≤
      (Dispatch.choices Q.val x (chosen P x y e Q z) (edgeLabel Q.val y z e) e).card := by
  obtain ⟨a,ea,hw,_⟩ := chosen_spec P x y e Q z hz
  rw [edgeLabel_eq ea]
  have r := available_inside (LowSquare.sample f Q).B ((Q.property.2.2 e).mpr he) hw
    (Or.inl rfl : 2 = 2 ∨ 2 = 1 ∧ Q.val.miss x a)
  rw [space_A] at r
  unfold Dispatch.choices
  rw [space_A]
  exact r

theorem choices_M (f : Frame G P x y) (he : P.miss y e)
    (Q : Space P x y) (z : V) (hz : z ∈ Q.val.marks x y) :
    (P.missing x).card - 1 ≤
      (Dispatch.choices Q.val x ∅ (edgeLabel Q.val y z e) e).card := by
  obtain ⟨a,ma,ea⟩ := (mem_filter.mp hz).2
  rw [edgeLabel_eq ea]
  have r := available_inside (LowSquare.sample f Q).B ((Q.property.2.2 e).mpr he)
    (show UniformWitness Q.val x y a e ∅ from .inl ⟨ma,rfl⟩)
    (Or.inr ⟨rfl,ma⟩ : 1 = 2 ∨ 1 = 1 ∧ Q.val.miss x a)
  rw [space_A] at r
  unfold Dispatch.choices
  rw [space_A]
  exact r

theorem cap_Z (f : Frame G P x y) (e : Fin D) (Q : Space P x y) :
    ((Z Q.val x y e).card:ℝ) ≤ 1*D := by
  rw [(Z_scaled (LowSquare.sample f Q).B e).1,one_mul]
  exact sub_le_self _ (Nat.cast_nonneg _)

theorem mean_Z (f : Frame G P x y) (e : Fin D) (hd : 0 < D) :
    mean (fun Q : Space P x y => ((Z Q.val x y e).card:ℝ)) =
      (1-destRate P x y e)*1*D := by
  have dp : (0:ℝ) < D := by exact_mod_cast hd
  have cp : (0:ℝ) < Fintype.card (Space P x y) := Nat.cast_pos.mpr Fintype.card_pos
  unfold destRate mean
  simp_rw [show ∀ Q : Space P x y, ((Z Q.val x y e).card:ℝ) =
    (D:ℝ) - (longV Q.val x y e).card from fun Q => (Z_scaled (LowSquare.sample f Q).B e).1]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  field_simp
  ring

theorem cap_M (f : Frame G P x y) (hd : 0 < D) (Q : Space P x y) :
    ((Q.val.marks x y).card:ℝ) = ((P.missing x).card:ℝ)/D*D := by
  rw [marks_card (LowSquare.sample f Q).B,space_A, div_mul_cancel₀ _ (by positivity)]

theorem mean_M (f : Frame G P x y) (hd : 0 < D) :
    mean (fun Q : Space P x y => ((Q.val.marks x y).card:ℝ)) =
      1*(((P.missing x).card:ℝ)/D)*D := by
  have cp : (0:ℝ) < Fintype.card (Space P x y) := Nat.cast_pos.mpr Fintype.card_pos
  unfold mean
  simp_rw [cap_M f hd]
  rw [sum_const,nsmul_eq_mul,card_univ,mul_div_cancel_left₀ _ cp.ne',one_mul]

end
end V6.DCount.Initial
