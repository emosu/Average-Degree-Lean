import V6.InitialNumericResidual

/-! The reduction at the concrete weights of Lemma 4.4. No upper bound
on the remaining test count is assumed. -/
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P : Color V D}
  {x y z : V} {e : Fin D} {F : Finset (Fin D)} {α β : ℝ}

def chosen (P : Color V D) (x y : V) (e : Fin D) :=
  (choose_family P x y e).choose

theorem chosen_spec (P : Color V D) (x y : V) (e : Fin D) :
    ∀ Q : Space P x y, ∀ z ∈ Z Q.val x y e, FailsAt Q.val x y e z (chosen P x y e Q z) :=
  (choose_family P x y e).choose_spec

def markWeight (G : Graph V) (D : ℕ) (t : V) := Uniform.ell D (G.p D t)

def failureWeight (G : Graph V) (D : ℕ) (x t : V) :=
  Uniform.pair ((G.deg x:ℝ)/D) ((G.deg t:ℝ)/D) * markWeight G D t

theorem ell_bounds (hd : 36 ≤ D) (m : ℕ) :
    0 ≤ Uniform.ell D m ∧ Uniform.ell D m ≤ 2/3*(D:ℝ)-11 ∧
      Uniform.ell D m ≤ ((m-11:ℕ):ℝ) := by
  have d : (36:ℝ) ≤ D := by exact_mod_cast hd
  unfold Uniform.ell
  refine ⟨le_min (le_max_right _ _) (by linarith),
    (min_le_right _ _).trans (by linarith),(min_le_left _ _).trans ?_⟩
  refine max_le ?_ (Nat.cast_nonneg _)
  by_cases hm : 11 ≤ m
  · rw [Nat.cast_sub hm,Nat.cast_ofNat]
  have a : (m:ℝ) ≤ 11 := by exact_mod_cast (by omega : m ≤ 11)
  linarith [Nat.cast_nonneg (α := ℝ) (m-11)]

theorem pair_bounds (s t : ℝ) : 0 ≤ Uniform.pair s t ∧ Uniform.pair s t ≤ 1 := by
  unfold Uniform.pair
  exact ⟨le_max_right _ _,max_le (sub_le_self _ (sq_nonneg _)) zero_le_one⟩

theorem mark_reduction (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hs : (G.deg x:ℝ)/D ≤ 1/3) :
    let s := (G.deg x:ℝ)/D
    let m := G.p D x
    let t := 1/(m:ℝ)
    let H := ((P.missing x).card:ℝ)/D
    markCost G P x y (markWeight G D) ≤
      Uniform.JM m s t + (testM P x y e + rateM P x y e / (4*H) - NM m s t) :=
  expected_marks h hd f he hs (fun t => (ell_bounds hd (G.p D t)).1)
    (fun t => (ell_bounds hd (G.p D t)).2.1) (fun t => (ell_bounds hd (G.p D t)).2.2)

theorem failure_reduction (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hx : 12 ≤ G.p D x) :
    let s := (G.deg x:ℝ)/D
    let m := G.p D x
    let t := 1/(m:ℝ)
    let q := destRate P x y e
    let b := (4/11)/Uniform.v s
    failureCost G P x y e (failureWeight G D x) b ≤
      Uniform.X m s t q (Uniform.cap s) (Uniform.T₂ (m-1)) + b * (s-q-1/(D:ℝ)) +
      (testZ P x y e (chosen P x y e) + b * rateZ P x y e - NZ m s t q) := by
  intro s m t q b
  obtain ⟨_,_,vp,vu,al,au,_,weight⟩ := ((h.lemma_4_4 hd).2 x).1 hx
  have hb : 1/4 ≤ b := (le_div_iff₀ vp).mpr (by linarith only [vu])
  have small (u) : failureWeight G D x u ≤ ((G.p D u - 11 : ℕ):ℝ) := by
    obtain ⟨l,_,cap⟩ := ell_bounds hd (G.p D u)
    exact (mul_le_of_le_one_left l (pair_bounds s ((G.deg u:ℝ)/D)).2).trans cap
  have pos (u) : 0 ≤ failureWeight G D x u :=
    mul_nonneg (pair_bounds _ _).1 (ell_bounds hd _).1
  have ub (u) : failureWeight G D x u ≤ Uniform.cap s * D - 11 := by
    by_cases hu : 12 ≤ G.p D u
    · exact weight u hu
    refine (small u).trans ?_
    rw [Nat.sub_eq_zero_of_le (by omega : G.p D u ≤ 11),Nat.cast_zero,sub_nonneg]
    rw [← mul_div_assoc,mul_one] at al
    exact (div_le_iff₀ (h.normalized hd x).pos).mp al
  exact expected_Z h hd f he hx (chosen_spec P x y e) au hb pos ub small

end
end V6.DCount.Initial
