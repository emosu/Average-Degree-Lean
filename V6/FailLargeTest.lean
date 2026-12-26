import V6.FailLargeCost

/-! Expected costs with the explicit remaining contribution from restoration. -/
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {A : Finset (Fin D)} {G : Graph V} {e : Fin D} {l n : ℕ} {marks : Bool}
  {F : Space P x y → Fin D → V → Finset (V × V)} {s : ℝ}
open DCount Persist Graph Graph.Chain FailCover FailOmit

namespace Large
variable (B : Large G P x y e A n marks)

theorem main (crit : G.Critical D) (frame : Frame G P x y) (hk : 136 ≤ A.card) (hl : 0 < l)
    (drop : mean (fun Q : Space P x y => Persist.countZ Q.val x y e A n) ≤
      mean (fun Q : Space P x y => Persist.countZ Q.val x y e A (n+1)) + 2*D/l)
    (ok : ∀ Q d t, ∀ p ∈ F Q d t, FailDraw.Eligible Q.val x y e n (B.chosen Q) d t p)
    (ctx : ∀ Q, within G (B.SZ Q) (F Q)) :
    let s := (G.deg x : ℝ) / D
    B.cost F ≤ s*affine s B.meanZ - B.tf + 1000/A.card + 120/l + 96/Real.sqrt D + 4*B.restore F := by
  intro s
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr ((crit.deg_pos x).trans_le (crit.cap x))
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hd.le
  have hu : s ≤ 1 := (div_le_one hd).mpr (Nat.cast_le.mpr (crit.cap x))
  have os : (Aᶜ.card:ℝ) ≤ s*D := by
    unfold s
    rw [div_mul_cancel₀ _ hd.ne',B.ha,card_compl,Fintype.card_fin,
      missing_card_start frame.B.empty ((frame.deg x).le.trans (crit.cap x)),frame.deg]
    apply Nat.cast_le.mpr
    omega
  obtain ⟨hz,hv,ht⟩ := B.controls crit
  have k : 2 ≤ A.card := by omega
  exact clear_factor hs hu hz hv ht (by exact_mod_cast hk : 136 ≤ (A.card:ℝ))
    (B.restore_nonneg k) (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    (B.raw crit frame.B k os hs hu hl drop ok ctx)

theorem rough (crit : G.Critical D) (frame : Frame G P x y) (hd : 64 ≤ D)
    (hk : 136 ≤ A.card) (hl : 8 ≤ l)
    (drop : mean (fun Q : Space P x y => Persist.countZ Q.val x y e A n) ≤
      mean (fun Q : Space P x y => Persist.countZ Q.val x y e A (n+1)) + 2*D/l)
    (ok : ∀ Q d t, ∀ p ∈ F Q d t, FailDraw.Allowed Q.val x y e n d t p)
    (ctx : ∀ Q, within G (B.SZ Q) (F Q)) :
    B.cost F ≤ 64 := by
  have h := B.main crit frame hk (by omega : 0 < l) drop (F := F)
    (fun Q d t p hp => Or.inl (ok Q d t p hp)) ctx
  dsimp only at h
  rw [B.restore_zero ok] at h
  have kp : 136 ≤ (A.card:ℝ) := by exact_mod_cast hk
  have lp : 8 ≤ (l:ℝ) := by exact_mod_cast hl
  have dp : 64 ≤ (D:ℝ) := by exact_mod_cast hd
  have rp : 8 ≤ Real.sqrt D := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by linarith)
  have a : 1000/(A.card:ℝ) ≤ 8 := (div_le_iff₀ (by linarith : 0 < (A.card:ℝ))).mpr (by linarith)
  have b : 120/(l:ℝ) ≤ 15 := (div_le_iff₀ (by linarith : 0 < (l:ℝ))).mpr (by linarith)
  have c : 96/Real.sqrt D ≤ 12 := (div_le_iff₀ (by linarith : 0 < Real.sqrt D)).mpr (by linarith)
  obtain ⟨hz,hv,ht⟩ := B.controls crit
  have hs : 0 ≤ (G.deg x:ℝ)/D := by positivity
  have hu : (G.deg x:ℝ)/D ≤ 1 := (div_le_one (by linarith : 0 < (D:ℝ))).mpr
    (Nat.cast_le.mpr (crit.cap x))
  have cap := mul_le_mul_of_nonneg_left (affine_upper hs hu hz hv) hs
  linarith only [h,a,b,c,ht,hu,cap]

end Large
end
end V6.FailWalk
