import V6.JointEta

/-! For fixed m, charge all inside colors and eta together using the
small-neighbor concentration estimate, before taking the mean. -/
namespace V6.Joint
open Color Graph Graph.Chain Real Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P Q : Color V D} {x y u v w t : V}
  {R I : Finset (Fin D)} {a g e i : Fin D}

def fixedOmissions (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (I : Finset (Fin D)) (j : ℕ) :=
  ∑ v ∈ primed G P x y e true I j, ((P.missing v ∩ insert e (P.missing x)).card:ℝ)

namespace Eta

theorem fixed_small (f : Frame G P x y) (Q : Space P x y) (I : Finset (Fin D))
    (e : Fin D) (j : ℕ) : primed G Q.val x y e true I j ⊆ P.smallNbr x y x := by
  intro v hv
  obtain ⟨a,ea,_⟩ := candidate_iff.mp (mem_filter.mp (mem_filter.mp hv).1).1
  have ad := (Q.property.1 x v).mp ⟨a,ea⟩
  have small := ((mem_filter.mp hv).2 rfl).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,.inl ad,(adj_ne ad).symm,
    fun eq => f.B.empty (eq ▸ ad)⟩,?_⟩
  rw [f.deg]
  change (G.p D v:ℝ) ≤ _
  by_cases one : 1 ≤ G.p D v
  · have p : (1:ℝ) ≤ G.p D v := by exact_mod_cast one
    nlinarith
  · rw [show G.p D v = 0 by omega,Nat.cast_zero]
    exact sq_nonneg _

omit [Fintype V] in
theorem count (P : Color V D) (T A : Finset V) (sub : T ⊆ A)
    (B : Finset (Fin D)) (hd : 2 ≤ D) :
    (∑ v ∈ T, ((P.missing v ∩ B).card:ℝ)) ≤ B.card * P.maxMiss A hd := by
  calc
    _ = ∑ v ∈ T, ∑ c ∈ B, if P.miss v c then (1:ℝ) else 0 := by
      refine sum_congr rfl fun v _ => ?_
      have eq : P.missing v ∩ B = B.filter (P.miss v) := by
        ext c
        simp only [mem_inter,mem_missing,mem_filter,and_comm]
      rw [eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ∑ _c ∈ B, P.maxMiss A hd := by
      rw [sum_comm]
      refine sum_le_sum fun c _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have b : ((T.filter (P.miss · c)).card:ℝ) ≤ P.missesOn A c :=
        Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))
      exact b.trans ((le_sup'_iff (color_nonempty hd)).mpr ⟨c,mem_univ _,le_rfl⟩)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem fixed_point (f : Frame G P x y) (he : P.miss y e) (hd : 2 ≤ D)
    (I : Finset (Fin D)) (j : ℕ) (Q : Space P x y) :
    fixedOmissions G Q.val x y e I j ≤
      (((P.missing x).card:ℝ)+1) * Q.val.maxMiss (P.smallNbr x y x) hd := by
  have b := count Q.val _ _ (fixed_small f Q I e j) (insert e (Q.val.missing x)) hd
  have eq : Q.val.missing x = P.missing x := by
    ext c
    exact mem_missing.trans ((Q.property.2.1 _).trans mem_missing.symm)
  have ne : e ∉ Q.val.missing x := by
    rw [eq]
    exact fun m => f.B.block.disj f.B.ne f.B.empty (mem_missing.mp m) he
  rw [card_insert_of_not_mem ne,Nat.cast_add,Nat.cast_one] at b
  exact b.trans_eq (by rw [eq])

end Eta

theorem fixed_omissions_mean (f : Frame G P x y) (he : P.miss y e) (hd : 2 ≤ D)
    (I : Finset (Fin D)) (j : ℕ) :
    mean (fun Q : Space P x y => fixedOmissions G Q.val x y e I j) ≤
      (((P.missing x).card:ℝ)+1) * (99*(log D)^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lemma_6_1_small f.B x hd)
    (by positivity : 0 ≤ ((P.missing x).card:ℝ)+1))
  unfold mean
  rw [← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun Q _ =>
    Eta.fixed_point f he hd I j Q) (Nat.cast_nonneg _)

end
end V6.Joint