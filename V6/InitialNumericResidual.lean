import V6.InitialNumericAverage
import V6.InitialNumericUniform
import V6.Uniform

/-! Expected walk charges with the remaining test counts displayed
as exact residuals relative to the constants in Lemma 4.4. -/
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P : Color V D}
  {x y z : V} {e : Fin D} {F : Finset (Fin D)} {α β : ℝ}

variable {l : V → ℝ} {W : Space P x y → V → Finset (Fin D)}

theorem X_eq (h : G.Critical D) (hd : 36 ≤ D) (hx : 12 ≤ G.p D x) (q α : ℝ) :
    let s := (G.deg x:ℝ)/D
    let t := 1/(G.p D x:ℝ)
    let u := 1/(D:ℝ)
    Uniform.X (G.p D x) s t q α (Uniform.T₂ (G.p D x-1)) =
      A D (G.deg x) (G.p D x+1) 2 α * (1-q) +
      ((2*(α-10*u)+1/4)*(s-q-u)+(s-2*u)*u) + NZ (G.p D x) s t q := by
  intro s t u
  have sum : G.p D x + G.deg x = D := Nat.sub_add_cancel (h.cap x)
  have ht : t ≤ 1/12 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hx)
  rw [split_X _ _ _ _ _ ht,(h.normalized hd x).u_eq (by omega),
    A_Z D (G.deg x) (G.p D x) α (by omega) hx sum]

theorem root_size (h : G.Critical D) (f : Frame G P x y) :
    (P.missing x).card = G.p D x + 1 := by
  rw [missing_card_start f.B.empty ((f.deg x).le.trans (h.cap x)),f.deg,Graph.p]

theorem initial_cap (h : G.Critical D) (hd : 36 ≤ D) (hx : 12 ≤ G.p D x)
    (ha : α ≤ 2/3) (ub : ∀ t, l t ≤ α*D-11) (cap : ∀ t, l t ≤ ((G.p D t - 11 : ℕ):ℝ)) :
    l x ≤ min (1 - (G.deg x:ℝ)/D) (2/3)*D - 11 := by
  have hx' := cap x
  have p := h.normalized hd x
  rw [Nat.cast_sub (by omega : 11 ≤ G.p D x),Nat.cast_ofNat,p.eqn] at hx'
  rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg _),le_sub_iff_add_le,le_min_iff]
  constructor
  · linarith only [hx']
  · linarith only [ub x,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) D)]

theorem expected_Z (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hx : 12 ≤ G.p D x)
    (hw : ∀ Q, ∀ z ∈ Z (Q : Space P x y).val x y e, FailsAt Q.val x y e z (W Q z))
    (ha : α ≤ 2/3) (hb : 1/4 ≤ β)
    (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ α*D-11)
    (cap : ∀ t, l t ≤ ((G.p D t - 11 : ℕ):ℝ)) :
    let s := (G.deg x:ℝ)/D
    let m := G.p D x
    let t := 1/(m:ℝ)
    let q := destRate P x y e
    failureCost G P x y e l β ≤
      Uniform.X m s t q α (Uniform.T₂ (m-1)) + β * (s-q-1/(D:ℝ)) +
      (testZ P x y e W + β * rateZ P x y e - NZ m s t q) := by
  intro s m t q
  have k := root_size h f
  have u := average_Z h (by omega) f he (by omega) hw hb pos ub cap
    (initial_cap h hd hx ha ub cap)
  rw [k] at u
  rw [X_eq h hd hx]
  exact u.trans (le_of_eq (by ring))

theorem expected_marks (h : G.Critical D) (hd : 36 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hs : (G.deg x:ℝ)/D ≤ 1/3)
    (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ 2/3*D-11)
    (cap : ∀ t, l t ≤ ((G.p D t - 11 : ℕ):ℝ)) :
    let s := (G.deg x:ℝ)/D
    let m := G.p D x
    let t := 1/(m:ℝ)
    let H := ((P.missing x).card:ℝ)/D
    markCost G P x y l ≤
      Uniform.JM m s t + (testM P x y e + rateM P x y e / (4*H) - NM m s t) := by
  intro s m t H
  have k := root_size h f
  have hx : 12 ≤ G.p D x := by
    have p := h.normalized hd x
    have large : (12:ℝ) ≤ G.p D x := by
      rw [p.eqn]
      exact (show (12:ℝ) ≤ 36*(2/3) by norm_num).trans
        (mul_le_mul p.large (by linarith only [hs]) (by norm_num) (Nat.cast_nonneg _))
    exact_mod_cast large
  have u := average_marks h (by omega) f he (by omega) pos ub cap
    (initial_cap h hd hx (le_refl _) ub cap)
  have sum : G.p D x + G.deg x = D := Nat.sub_add_cancel (h.cap x)
  rw [JM_eq D (G.deg x) (G.p D x) (by omega) hx sum hs,← k]
  exact u.trans (le_of_eq (by ring))

end
end V6.DCount.Initial
