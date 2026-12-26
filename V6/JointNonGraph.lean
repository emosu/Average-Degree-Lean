import V6.JointNonMean
import V6.JointFirst
import V6.LowSquareBase

/-! The first of the two nonregular costs, in the actual restricted set
of destinations V'. The level can be fixed arbitrarily. -/
namespace V6.Joint
open Color Graph Graph.Chain Real Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P Q : Color V D} {x y u v w t : V}
  {R I : Finset (Fin D)} {a g e i : Fin D}

def nonAbs (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (I : Finset (Fin D)) (j : ℕ) : Finset (V × Fin D) :=
  univ.filter fun p => p.1 ∈ primed G P x y e true I j ∧ p.2 ≠ e ∧ p.2 ∉ P.missing x ∧
    ¬ regular P x y p.1 true I j p.2 ∧ P.miss p.1 p.2

namespace Image

def missPay (P : Color V D) (v : V) (g : Fin D) : ℝ :=
  if ((P.missing v).card:ℝ) ≤ log D ∧ P.miss v g then 1 else 0

theorem log_nn (hd : 2 ≤ D) : 0 ≤ log (D:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))

omit [Fintype V] in
theorem miss_cap (P : Color V D) (hd : 2 ≤ D) (v : V) :
    ∑ g, missPay P v g ≤ log (D:ℝ) := by
  by_cases cheap : ((P.missing v).card:ℝ) ≤ log D
  · simp only [missPay,cheap,true_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact cheap
  · simpa [missPay,cheap] using log_nn hd

theorem missing_send (h : G.Critical D) (f : Frame G P x y) (hk : 2 ≤ (P.missing x).card)
    (isub : I ⊆ P.missing x) (Q : Space P x y) (p : V × Fin D)
    (hp : p ∈ nonAbs G Q.val x y e I j) :
    ∃ u a i, Nonregular Q.val x y u p.1 (P.missing x \ I) a p.2 i ∧
      (1:ℝ) ≤ missPay (Q.val.sweep x i p.2) p.1 p.2 := by
  obtain ⟨hv,ne,co,nr,miss⟩ := (mem_filter.mp hp).2
  obtain ⟨a,xv,_⟩ := candidate_iff.mp (mem_filter.mp (mem_filter.mp hv).1).1
  have na : p.2 ≠ a := fun eq => miss ⟨x,eq.symm ▸ Q.val.symm xv⟩
  have b := LowSquare.sample f Q
  have A : Q.val.missing x = P.missing x := by
    ext c
    exact mem_missing.trans ((Q.property.2.1 c).trans mem_missing.symm)
  obtain ⟨_,u,i,s⟩ := irregular b.B (by rw [A]; exact isub) hv xv na ne co nr
  rw [A] at s
  have mg := s.keep_absence b.B ((b.deg _).le.trans (h.cap _)) (by rwa [A]) miss
  have vx := (adj_ne (P := Q.val) ⟨_,xv⟩).symm
  have vy : p.1 ≠ y := fun eq => b.B.empty ⟨a,eq ▸ xv⟩
  have ad : ∀ v w, (Q.val.sweep x i p.2).adj v w ↔ Q.val.adj v w := fun _ _ => sweep_adj
  have small : (((Q.val.sweep x i p.2).missing p.1).card:ℝ) ≤ log D := by
    rw [missing_card_other vx vy,switched_degree ad,b.deg]
    exact ((mem_filter.mp hv).2 rfl).1
  exact ⟨u,a,i,s,by simp [missPay,small,mg]⟩

end Image

theorem nonAbs_mean (h : G.Critical D) (f : Frame G P x y) (hd : 2 ≤ D)
    (hk : 2 ≤ (P.missing x).card) (isub : I ⊆ P.missing x)
    (good : (∑ v ∈ G.N y, (G.p D v:ℝ)) ≤ (D:ℝ)*log D) (e : Fin D) (j : ℕ) :
    mean (fun Q : Space P x y => ((nonAbs G Q.val x y e I j).card:ℝ)) ≤
      log D * (((P.missing x).card:ℝ)*(log D + 13*√(D:ℝ))) := by
  have m := Image.expectation f.B hd f.E good (P.missing x \ I)
    (fun Q => nonAbs G Q.val x y e I j) (fun _ _ => 1) Image.missPay (log D)
    (Image.log_nn hd) (by intro Q v c; unfold Image.missPay; split <;> norm_num)
    (fun Q => Image.miss_cap Q.val hd) (Image.missing_send h f hk isub)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using m

end
end V6.Joint