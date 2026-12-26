import V6.FailLargePoint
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
open DCount Persist
variable {e : Fin D} {l n : ℕ}
  {F : Space P x y → Fin D → V → Finset (V × V)}
  {wit : Space P x y → V → Finset (Fin D)}
  {α : ℝ}
open Graph Graph.Chain FailCover FailOmit
set_option maxHeartbeats 2800000
variable {β u ε : ℝ} {L : V → ℝ} {marks : Bool}
open Batch
namespace Large
variable (B : Large G P x y e A n marks) {K : ℝ}


theorem walk_mean (crit : G.Critical D) (frame : Frame G P x y) (hd : 64 ≤ D)
    (hk : 2 < A.card) (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ reference G D t)
    (lb : L x ≤ u*D) (bp : 0 ≤ β) (bu : β ≤ 1)
    (avg : B.walkRate (reference G D) ≤ K) :
    B.pay L β ≤ B.massRate L + FailOmit.rate 3 K D + 3/(D:ℝ) +
      (G.deg x/(D:ℝ))*u*B.meanZ + B.tf +
      max β (1/4)*(B.meanZ-(G.p D x:ℝ)/D) := by
  have fee : mean B.adaptive ≤ FailOmit.rate 3 K D := by
    unfold adaptive
    rw [mean_div]
    refine adaptive_bounded crit frame hd (reference G D) (reference_pos G D)
      (ref_large G D) B.SZ (fun Q => (B.q Q).omitSet) 3 (fun Q => (B.q Q).subset) ?_ avg
    intro Q z hz
    simpa using (B.q Q).omit_size hz
  have h := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun Q _ =>
    B.walk_point crit hk Q lp cap lb bp bu) (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Space P x y)))
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib, sum_const,card_univ,nsmul_eq_mul,
    B.actual] at h
  have pos : (Fintype.card (Space P x y):ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  suffices B.pay L β ≤ B.massRate L + mean B.adaptive + 3/(D:ℝ) +
      (G.deg x/(D:ℝ))*u*B.meanZ + B.tf + max β (1/4)*(B.meanZ-(G.p D x:ℝ)/D) by
    linarith only [this,fee]
  unfold pay massRate meanZ tf mean
  simp only [← sum_div] at h ⊢
  refine (le_of_eq ?_).trans (h.trans_eq ?_)
  · rw [div_right_comm]; simp only [sum_add_distrib]
  · field_simp
    ring

theorem mass_mono (cap : ∀ t, L t ≤ reference G D t) :
    B.massRate L ≤ B.massRate (reference G D) := by
  unfold massRate mean Data.mass surviving
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
      sum_le_sum fun t _ => cap t) (by positivity)) (by positivity)

theorem ref_mass_nn : 0 ≤ B.massRate (reference G D) := by
  unfold massRate mean Data.mass surviving
  exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun t _ => reference_pos _ _ t) (by positivity)) (by positivity)



theorem rough_walk (crit : G.Critical D) (frame : Frame G P x y) (hd : 64 ≤ D)
    (hk : 2 < A.card) :
    B.walkRate (reference G D) ≤ B.massRate (reference G D) + 4 +
      FailOmit.rate 3 (B.walkRate (reference G D)) D := by
  have d : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have lb : reference G D x ≤ 1*(D:ℝ) := by
    rw [one_mul]
    exact (ref_le _ _ _).trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  have p := B.walk_mean crit frame hd hk (reference_pos _ _) (fun _ => le_rfl) lb
    zero_le_one le_rfl le_rfl
  have cmp : B.walkRate (reference G D) ≤ B.pay (reference G D) 1 := by
    unfold walkRate pay mean
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (sum_le_sum fun _ _ => sum_le_sum fun z _ => le_add_of_nonneg_right ?_)
      (by positivity)) (by positivity)
    unfold price
    split <;> linarith [Nat.cast_nonneg (α:=ℝ) (G.p D z)]
  have tf : B.tf ≤ 1 := by
    apply mean_le_const
    intro Q
    exact (div_le_one d).mpr (Nat.cast_le.mpr ((card_le_univ _).trans (Fintype.card_fin D).le))
  have le := (B.controls crit)
  have ret := mul_le_of_le_one_left le.1 ((div_le_one d).mpr (Nat.cast_le.mpr (crit.cap x)))
  have small : (3:ℝ)/D ≤ 1 := (div_le_one d).mpr (by exact_mod_cast (by omega : 3 ≤ D))
  rw [max_eq_left (by norm_num : (1:ℝ) ≥ 1/4)] at p
  linarith only [cmp,p,small,tf,le.2.1,ret,div_nonneg (Nat.cast_nonneg (α:=ℝ) (G.p D x)) d.le]

end Large

end
end V6.FailWalk