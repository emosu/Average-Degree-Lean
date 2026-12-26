import V6.FinalCostZ
import V6.FinalCostM
import V6.InitialNumericFinal

/-! Absorb the two signed residuals of Section 5 into the common
endpoint saving. The normalizing factors are those of the actual
test counts on the finite coloring space. -/
namespace V6.DCount
noncomputable section
set_option maxHeartbeats 3000000
variable {j k D n d m : ℕ} {d₀ b₀ R₀ B₀ N : ℝ}

namespace Initial
open Color Graph Graph.Chain Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {P : Color V D} {x y : V}

theorem rateZ_nonneg (P : Color V D) (x y : V) (e : Fin D) : 0 ≤ rateZ P x y e := by
  unfold rateZ Loss.mean
  exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem rateM_nonneg (P : Color V D) (x y : V) (e : Fin D) : 0 ≤ rateM P x y e := by
  unfold rateM Loss.mean
  exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem low_size (h : G.Critical D) (hd : 36 ≤ D) (hs : (G.deg x:ℝ)/D ≤ 1/3) :
    24 ≤ G.p D x := by
  have p := h.normalized hd x
  have b : (24:ℝ) ≤ G.p D x := by
    rw [p.eqn]
    exact (show (24:ℝ) ≤ 36*(2/3) by norm_num).trans
      (mul_le_mul p.large (by linarith only [hs]) (by norm_num) (Nat.cast_nonneg _))
  exact_mod_cast b

theorem costZ_eq (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y) (e : Fin D)
    (hx : 12 ≤ G.p D x) :
    FiniteCost 2 (P.missing x).card D ((P.missing x).card-2)
      1 (1-destRate P x y e) (G.deg x) =
    NZ (G.p D x) ((G.deg x:ℝ)/D) (1/(G.p D x:ℝ)) (destRate P x y e) := by
  have sum : G.p D x + G.deg x = D := Nat.sub_add_cancel (h.cap x)
  rw [root_size h f,show G.p D x + 1 - 2 = G.p D x - 1 by omega]
  exact FiniteCost_Z (by omega) hx sum _

theorem costM_eq (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y)
    (hs : (G.deg x:ℝ)/D ≤ 1/3) :
    FiniteCost 1 (P.missing x).card D ((P.missing x).card-1)
      (((P.missing x).card:ℝ)/D) 1 (G.deg x) =
    NM (G.p D x) ((G.deg x:ℝ)/D) (1/(G.p D x:ℝ)) := by
  have sum : G.p D x + G.deg x = D := Nat.sub_add_cancel (h.cap x)
  rw [root_size h f,Nat.add_sub_cancel]
  exact FiniteCost_M (by omega) (low_size h hd hs) sum

theorem residual_Z (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y) (e : Fin D)
    (hx : 12 ≤ G.p D x) (W : Space P x y → V → Finset (Fin D)) {β : ℝ}
    (hb : β ≤ 1-5*(1/(D:ℝ)))
    (cost : testZ P x y e W ≤
      FiniteCost 2 (P.missing x).card D ((P.missing x).card-2)
        1 (1-destRate P x y e) (G.deg x) - Saving.f D*rateZ P x y e/1) :
    testZ P x y e W + β*rateZ P x y e -
      NZ (G.p D x) ((G.deg x:ℝ)/D) (1/(G.p D x:ℝ)) (destRate P x y e) ≤ 0 := by
  rw [costZ_eq h hd f e hx,div_one] at cost
  rw [mul_one_div] at hb
  have gain := mul_le_mul_of_nonneg_right (hb.trans (Saving.f_lower D)) (rateZ_nonneg P x y e)
  exact sub_nonpos.mpr ((add_le_add le_rfl gain).trans (le_sub_iff_add_le.mp cost))

theorem residual_M (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y) (e : Fin D)
    (hs : (G.deg x:ℝ)/D ≤ 1/3)
    (cost : testM P x y e ≤ FiniteCost 1 (P.missing x).card D ((P.missing x).card-1)
      (((P.missing x).card:ℝ)/D) 1 (G.deg x) - Saving.f D*rateM P x y e/(((P.missing x).card:ℝ)/D)) :
    testM P x y e + rateM P x y e/(4*(((P.missing x).card:ℝ)/D)) -
      NM (G.p D x) ((G.deg x:ℝ)/D) (1/(G.p D x:ℝ)) ≤ 0 := by
  rw [costM_eq h hd f hs] at cost
  have p : (36:ℝ) ≤ D := by exact_mod_cast hd
  have b : (1:ℝ)/4 ≤ Saving.f D := by
    refine le_trans ?_ (Saving.f_lower D)
    have t : (5:ℝ)/D ≤ 3/4 := (div_le_iff₀ (by linarith : (0:ℝ) < D)).mpr (by linarith)
    linarith
  have gain := mul_le_mul_of_nonneg_right b (rateM_nonneg P x y e)
  rw [show rateM P x y e/(4*(((P.missing x).card:ℝ)/D)) =
      (1/4)*rateM P x y e/(((P.missing x).card:ℝ)/D) by ring]
  exact sub_nonpos.mpr ((add_le_add le_rfl
    (div_le_div_of_nonneg_right gain (by positivity))).trans (le_sub_iff_add_le.mp cost))

end Initial

end
end V6.DCount
