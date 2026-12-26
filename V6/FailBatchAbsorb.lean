import V6.FailBatchMean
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
set_option maxHeartbeats 2400000
namespace Batch
variable (B : Batch G P x y e A I n) {L : V → ℝ} {K : ℝ}

def factor (D k : ℕ) := (((3+k:ℕ):ℝ)+10)/(Real.log D)^2
def coverFee (D k : ℕ) :=
  (FailSelect.smallPrice D (3+k) (99*(Real.log D)^2) + (Real.log D)^2)/D

def error (D k l : ℕ) :=
  24 * factor D k + coverFee D k + remainder D k 52 + priceError D k + 6/(l:ℝ)

theorem factor_nn (D k : ℕ) : 0 ≤ factor D k := by unfold factor; positivity

theorem remainder_nn (hd : 64 ≤ D) (k : ℕ) (h : 0 < cutoff D) :
    0 ≤ remainder D k 0 := by
  have u := log_sq_one hd
  have v := Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast (show 1 ≤ D by omega))
  unfold remainder priceError reserveRate FailOmit.rate
  have := sub_pos.mpr u
  positivity

theorem absorption {k : ℕ} {M Y : ℝ}
    (hd : 64 ≤ D) (hr : 0 < cutoff D) (h₁ : factor D k ≤ 1/4)
    (h₂ : coverFee D k ≤ 1) (h₃ : remainder D k 52 ≤ 1)
    (mp : 0 ≤ M) (m : (1-factor D k)*M ≤ 15 + 2 + coverFee D k)
    (y : Y ≤ M + 1 + remainder D k Y) : M ≤ 24 ∧ Y ≤ 52 := by
  have mc : M ≤ 24 := by linarith only [mul_le_mul_of_nonneg_right h₁ mp,m,h₂]
  refine ⟨mc,?_⟩
  by_contra! big
  have lin : Y*remainder D k 52 - 52*remainder D k Y = (Y-52)*remainder D k 0 := by
    unfold remainder reserveRate FailOmit.rate
    ring
  have hit := mul_nonneg (sub_nonneg.mpr big.le) (remainder_nn hd k hr)
  linarith only [lin,hit,mc,y,big,mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ Y)]

theorem reference_pos (G : Graph V) (D : ℕ) (t : V) : 0 ≤ reference G D t :=
  Nat.cast_nonneg _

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

end Batch

end
end V6.FailWalk