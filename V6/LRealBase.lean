import V6.LBasic
import V6.LowCoefTypes

/-! Normalize the cardinalities in the proof of Lemma 3.5 at one blank.
The same coloring space occurs on both sides of every interchange bound. -/
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a b c i j : Fin D}

def avgN (P : Color V D) (x y : V) (n : ℕ) : ℝ :=
  (n : ℝ) / Fintype.card (Space P x y)

theorem avgN_nonneg (P : Color V D) (x y : V) (n : ℕ) : 0 ≤ avgN P x y n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem avgN_add (P : Color V D) (x y : V) (a b : ℕ) :
    avgN P x y (a+b) = avgN P x y a + avgN P x y b := by
  simp only [avgN,Nat.cast_add,add_div]

theorem avgN_mul (P : Color V D) (x y : V) (a b : ℕ) :
    avgN P x y (a*b) = (a:ℝ)*avgN P x y b := by
  simp only [avgN,Nat.cast_mul,mul_div_assoc]

theorem avgN_mono (P : Color V D) (x y : V) {a b : ℕ} (h : a ≤ b) :
    avgN P x y a ≤ avgN P x y b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem Setup.big (h : Setup G P x y e) : (0:ℝ) < D := by
  exact_mod_cast (show 0 < D from lt_of_lt_of_le (by decide) h.large)

theorem AtT.ranges (h : AtT G P x y e t) :
    LowCoef.Range ((G.deg x:ℝ)/D) ((G.deg t:ℝ)/D) := by
  have hd := h.big
  have low : 3*(G.deg x:ℝ) < D := by exact_mod_cast h.low
  have small : 3*(G.deg t:ℝ) < D := by exact_mod_cast h.small
  have pos (v : V) : (0 : ℝ) < G.deg v := by
    obtain ⟨u,hu⟩ := h.crit.neighbor v
    exact_mod_cast (show 0 < G.deg v from card_pos.mpr ⟨u,mem_N.mpr hu⟩)
  exact ⟨div_pos (pos x) hd,(div_lt_iff₀ hd).mpr (by linarith),
    div_pos (pos t) hd,(div_lt_iff₀ hd).mpr (by linarith)⟩

local notation "r₀" => ((G.deg x:ℝ)/D)
local notation "v₀" => ((G.deg t:ℝ)/D)
local notation "κ" => (D-G.deg x-G.deg t : ℕ)

theorem AtT.kcast (h : AtT G P x y e t) :
    (κ:ℝ) = (D:ℝ) * LowCoef.hh r₀ v₀ := by
  have q : G.deg t ≤ D-G.deg x := by have := h.kpos; omega
  rw [Nat.cast_sub q,Nat.cast_sub (h.crit.cap x)]
  have hd := h.big
  unfold LowCoef.hh
  field_simp

theorem AtT.tauk (h : AtT G P x y e t) : LowCoef.tau D r₀ v₀ * (κ:ℝ) = 1 := by
  rw [h.kcast,LowCoef.tau]
  exact div_mul_cancel₀ _ (mul_pos h.big h.ranges.hpos).ne'

theorem AtT.wcast (h : AtT G P x y e t) :
    LowCoef.tau D r₀ v₀ * (↑(G.deg x - 2 : ℕ) : ℝ) = LowCoef.W D r₀ v₀ := by
  rw [Nat.cast_sub h.min,Nat.cast_ofNat,LowCoef.W,mul_div_cancel₀ _ h.big.ne',mul_comm]

theorem AtT.fcast (h : AtT G P x y e t) :
    LowCoef.tau D r₀ v₀ * (↑(D - G.deg x + 1 : ℕ) : ℝ) =
      LowCoef.U r₀ v₀ + LowCoef.tau D r₀ v₀ := by
  rw [← h.ranges.Ftau h.big,mul_div_cancel₀ _ h.big.ne',Nat.cast_add,
    Nat.cast_sub (h.crit.cap x),Nat.cast_one,mul_comm]

theorem AtT.tcast (h : AtT G P x y e t) :
    LowCoef.tau D r₀ v₀ * (G.deg t : ℝ) = v₀ / LowCoef.hh r₀ v₀ := by
  have hd := h.big
  have hp := h.ranges.hpos
  unfold LowCoef.tau
  field_simp

theorem AtT.ucast (h : AtT G P x y e t) :
    LowCoef.tau D r₀ v₀ * (↑(κ + G.deg t : ℕ) : ℝ) = LowCoef.U r₀ v₀ := by
  rw [Nat.cast_add,mul_add,h.tauk,h.tcast]
  rfl

theorem AtT.twocast (h : AtT G P x y e t) :
    LowCoef.tau D r₀ v₀ * (↑(κ + 2 : ℕ) : ℝ) = 1+2*LowCoef.tau D r₀ v₀ := by
  rw [Nat.cast_add,mul_add,h.tauk,Nat.cast_ofNat,mul_comm _ (2:ℝ)]

end
end V6.LCount
