import V6.LReal
import V6.LBridge11
import V6.LImage
import V6.LImageCost
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a b c i j : Fin D} {Q : Space P x y} {r : Tag V D} {o : Obs P x y}

set_option maxHeartbeats 900000
variable {T : Finset V}

theorem CI_total (h : Setup G P x y e) (nx : x ∉ T)
    (small : ∀ t ∈ T, 3 * G.deg t < D) :
    ∑ t ∈ T, (avgN P x y (Cset P x y e t).card + avgN P x y (Iset P x y e t).card) ≤
      ((G.deg x : ℝ)-2)*LowSquare.f G D x + 500*((G.deg x : ℝ)-2)*Real.sqrt (LowSquare.f G D x) := by
  let f := D - G.deg x + 1
  let m := Fintype.card (Space P x y)
  let b := G.deg x - 2
  let n := Nat.sqrt f
  have atT (t) (ht : t ∈ T) : AtT G P x y e t :=
    ⟨h,fun eq => nx (eq.symm ▸ ht),small t ht⟩
  have ce := CE_total h T nx small
  have nn := sum11 (T := T) h (fun t ht => ⟨(atT t ht).xt,small t ht⟩)
  let S := ∑ t ∈ T, (shortIm P x y e t n).card
  let U := ∑ t ∈ T, (longIm P x y e t n).card
  have short : f * S ≤ 6 * (n+3) * (m*b*(f+1)) := by
    apply le_trans _ (Nat.mul_le_mul_left (6*(n+3)) ce)
    unfold S
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro t ht
    exact (shortIm_bound (atT t ht) (show n = Nat.sqrt _ from rfl)).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have long : n * U ≤ m * (5*f) * b := by
    apply le_trans _ (Nat.mul_le_mul_right b nn)
    unfold U
    rw [mul_sum,sum_mul]
    exact sum_le_sum fun t ht => longIm_bound (atT t ht) n
  have ub : (∑ t ∈ T, ((Cset P x y e t).card + (Iset P x y e t).card)) ≤ m*b*(f+1)+S+U := by
    apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add_right ce S) U)
    unfold S U
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    have k := lowI (atT t ht)
    have p := im_partition P x y e t n
    omega
  have exactCost := image_cost (m := m) Fintype.card_pos h.f24 (show n = Nat.sqrt _ from rfl) short long
  have br : (b:ℝ) = (G.deg x:ℝ) - 2 := by rw [show b = G.deg x - 2 from rfl,Nat.cast_sub h.min]; norm_num
  rw [br] at exactCost
  simp only [← avgN_add]
  simp only [avgN,← sum_div,← Nat.cast_sum]
  exact (avgN_mono P x y ub).trans exactCost

theorem avg_total (P : Color V D) (x y : V) (T : Finset V) (A : V → ℕ) (c : ℕ)
    (h : ∑ t ∈ T, A t ≤ Fintype.card (Space P x y) * c) :
    ∑ t ∈ T, avgN P x y (A t) ≤ (c : ℝ) := by
  have hm : (0:ℝ) < Fintype.card (Space P x y) := by exact_mod_cast Fintype.card_pos
  simp only [avgN,← sum_div,← Nat.cast_sum]
  exact (avgN_mono P x y h).trans (by rw [avgN,Nat.cast_mul,mul_div_cancel_left₀ _ hm.ne'])

end
end V6.LCount
