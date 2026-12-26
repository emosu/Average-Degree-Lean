import V6.FDirectLate
import V6.LateScore
import V6.Lemma41

/-! The initial conversion with fixed labels is a permutation. Summing
before using the loss estimate therefore costs one copy per outside
absence label, and the other mixed row costs |A| copies. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x y z t : V}
    {a e g d i j c : Fin D} {A O F : Finset (Fin D)}

open Graph Graph.Chain
variable {G : Graph V}

theorem tableCost_nonneg (P : Color V D) (x : V) (e : Fin D)
    (hk : 2 ≤ (P.missing x).card) : 0 ≤ tableCost P x e := by
  have p : (2:ℝ) ≤ (P.missing x).card := by exact_mod_cast hk
  have q : 0 ≤ ((P.missing x).card:ℝ)-1 := by linarith
  unfold tableCost
  dsimp only
  exact sum_nonneg fun _ _ => add_nonneg
    (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) q)
    (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) q))

private theorem change_sweep (h : P.Blank x y) (g d : Fin D) :
    (∑ Q : Space P x y,
      (∑ i ∈ P.missing x, ∑ j ∈ (P.missing x).erase i,
        ((Late.lost (Q.val.sweep x i d) x g i j).card:ℝ)) /
        (((P.missing x).card:ℝ)*((P.missing x).card-1))) =
    ∑ Q : Space P x y, Late.score Q.val x g (P.missing x) := by
  simp_rw [Late.score_eq]
  rw [← sum_div,← sum_div]
  congr 1
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact Equiv.sum_comp (perm h (mem_missing.mp hi) d)
    (fun Q => ∑ j ∈ (P.missing x).erase i, ((Late.lost Q.val x g i j).card:ℝ))

private theorem table_color (h : P.Blank x y) (hg : g ∈ P.outside x e)
    (hk : 2 ≤ (P.missing x).card)
    (size : (P.missing x).card + (P.outside x e).card + 1 = D) :
    (∑ Q : Space P x y,
      ((∑ i ∈ P.missing x, ∑ j ∈ (P.missing x).erase i,
        ((Late.lost Q.val x g i j).card:ℝ)) / (((P.missing x).card:ℝ)-1) +
      ∑ d ∈ (P.outside x e).erase g,
        (∑ i ∈ P.missing x, ∑ j ∈ (P.missing x).erase i,
          ((Late.lost (Q.val.sweep x i d) x g i j).card:ℝ)) /
          (((P.missing x).card:ℝ)*((P.missing x).card-1)))) =
      ((D:ℝ)-2) * ∑ Q : Space P x y, Late.score Q.val x g (P.missing x) := by
  have p : (0:ℝ) < (P.missing x).card := by exact_mod_cast (show 0 < (P.missing x).card by omega)
  have eq (Q : Space P x y) :
      (∑ i ∈ P.missing x, ∑ j ∈ (P.missing x).erase i, ((Late.lost Q.val x g i j).card:ℝ)) /
        (((P.missing x).card:ℝ)-1) =
      (P.missing x).card * Late.score Q.val x g (P.missing x) := by
    rw [Late.score_eq,← mul_div_assoc, mul_div_mul_left _ _ p.ne']
  simp_rw [eq]
  rw [sum_add_distrib,← mul_sum]
  rw [sum_comm (t:=(P.outside x e).erase g)]
  simp_rw [change_sweep h g]
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hg,Nat.cast_sub
    (card_pos.mpr ⟨g,hg⟩ : 1 ≤ (P.outside x e).card),Nat.cast_one,← add_mul]
  have eq' : ((P.missing x).card:ℝ) + (P.outside x e).card + 1 = D := by exact_mod_cast size
  congr 1
  linarith

theorem table_mean (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hk : 2 ≤ (P.missing x).card) :
    Loss.mean (fun Q : Space P x y => tableCost Q.val x e) ≤
      ((D:ℝ)-2) * Loss.mean (fun Q : Space P x y =>
        ((P.outside x e).card:ℝ) - D * Saving.B Q.val x e (P.missing x).card) := by
  obtain ⟨kd,d,oc⟩ := base_sizes h f he
  have size : (P.missing x).card + (P.outside x e).card + 1 = D := by omega
  have p : 0 ≤ (D:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ D by omega))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Late.outside_loss f.B hk e (by omega)) p)
  unfold Loss.mean
  rw [← mul_div_assoc]
  congr 1
  simp only [tableCost,space_A,space_O]
  rw [sum_comm]
  conv_rhs => rw [sum_comm,mul_sum]
  exact sum_congr rfl fun _ hg => table_color f.B hg hk size

end
end V6.DCount.Dispatch
