import V6.InitialNumericMean

/-! The two weighted inequalities on the full coloring space,
with the expected test counts and saving terms displayed. -/
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P : Color V D}
  {x y z : V} {e : Fin D} {F : Finset (Fin D)} {α β : ℝ}

open Loss
variable {W : Space P x y → V → Finset (Fin D)} {l : V → ℝ}

def markCost (G : Graph V) (P : Color V D) (x y : V) (l : V → ℝ) :=
  mean (fun Q : Space P x y => ∑ z ∈ Q.val.marks x y,
    (T2 G D l z + (G.p D z:ℝ)/4)) / (P.missing x).card

def failureCost (G : Graph V) (P : Color V D) (x y : V) (e : Fin D) (l : V → ℝ) (β : ℝ) :=
  1 / (D:ℝ) * mean (fun Q : Space P x y => ∑ z ∈ Z Q.val x y e,
    (T2 G D l z + β * G.p D z))

def testZ (P : Color V D) (x y : V) (e : Fin D)
    (W : Space P x y → V → Finset (Fin D)) :=
  mean (fun Q : Space P x y => ∑ z ∈ Z Q.val x y e, tripleCount Q.val x y e (W Q) z) /
    (D:ℝ)^3

def testM (P : Color V D) (x y : V) (e : Fin D) :=
  mean (fun Q : Space P x y => ∑ z ∈ Q.val.marks x y,
    tripleCount Q.val x y e (fun _ => ∅) z) / (((P.missing x).card:ℝ) * (D:ℝ)^2)

def rateZ (P : Color V D) (x y : V) (e : Fin D) :=
  mean (fun Q : Space P x y =>
    ((Saving.R Q.val x e (Z Q.val x y e) ((P.missing x).card - 2)).card:ℝ)) / D

def rateM (P : Color V D) (x y : V) (e : Fin D) :=
  mean (fun Q : Space P x y =>
    ((Saving.R Q.val x e (Q.val.marks x y) ((P.missing x).card - 1)).card:ℝ)) / D

theorem average_Z (h : G.Critical D) (hd : 12 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hk : 13 ≤ (P.missing x).card)
    (hw : ∀ Q, ∀ z ∈ Z (Q : Space P x y).val x y e, FailsAt Q.val x y e z (W Q z))
    (hb : 1/4 ≤ β) (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ α*D-11)
    (cap : ∀ t, l t ≤ ((G.p D t - 11 : ℕ):ℝ))
    (hl : l x ≤ min (1 - (G.deg x:ℝ)/D) (2/3)*D - 11) :
    failureCost G P x y e l β ≤ testZ P x y e W +
      A D (G.deg x) (P.missing x).card 2 α * (1 - destRate P x y e) +
      ((G.deg x:ℝ)/D - 2*(1/(D:ℝ)))*(1/(D:ℝ)) +
      (2*(α-10*(1/(D:ℝ)))+1/4+β)*((G.deg x:ℝ)/D - destRate P x y e - 1/(D:ℝ)) +
      β * rateZ P x y e := by
  have dp : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  obtain ⟨ks,os⟩ := size_scaled h f he
  unfold failureCost testZ destRate rateZ
  rw [← mul_div_assoc β]
  refine mean_fail dp ks ?_
  intro Q
  have fQ := LowSquare.sample f Q
  have b := cost_Z h hd fQ ((Q.property.2.2 e).mpr he)
    (by rw [space_A]; exact hk) (hw Q) hb pos ub cap hl
  obtain ⟨sz,su⟩ := Z_scaled fQ.B e
  rw [sz,su,space_A,space_O,os] at b
  exact b

theorem average_marks (h : G.Critical D) (hd : 12 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (hk : 13 ≤ (P.missing x).card)
    (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ α*D-11)
    (cap : ∀ t, l t ≤ ((G.p D t - 11 : ℕ):ℝ))
    (hl : l x ≤ min (1 - (G.deg x:ℝ)/D) (2/3)*D - 11) :
    markCost G P x y l ≤ testM P x y e + A D (G.deg x) (P.missing x).card 1 α +
      ((G.deg x:ℝ)/D - 2*(1/(D:ℝ)))*(1/(D:ℝ))/(((P.missing x).card:ℝ)/D) +
      rateM P x y e / (4*(((P.missing x).card:ℝ)/D)) := by
  have dp : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have kp : (0:ℝ) < (P.missing x).card := by
    exact_mod_cast (by omega : 0 < (P.missing x).card)
  obtain ⟨_,os⟩ := size_scaled h f he
  unfold markCost testM rateM
  rw [← mul_div_assoc (4:ℝ),div_div_div_cancel_right₀ dp.ne']
  refine mean_marks dp kp ?_
  intro Q
  have b := cost_marks h hd (LowSquare.sample f Q) ((Q.property.2.2 e).mpr he)
    (by rw [space_A]; exact hk) pos ub cap hl
  rw [space_A,space_O,os] at b
  exact b

end
end V6.DCount.Initial
