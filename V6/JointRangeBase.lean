import V6.JointEdgeSumLayer

/-! Explicit cutoffs for the two ranges of Section 7. The multiplier
in the bound on the palette size is independent of the number of
enlargements. -/
namespace V6.Joint
open Color Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D h m l b : ℕ} {P : Color V D} {x : V}
  {fixed : Bool} {I R : Finset (Fin D)}

def rangeM (h : ℕ) : ℕ := (49*factor h)^2
def rangeLog (h : ℕ) : ℕ := 2 + 2*factor h*((h+2)*(h+34)+6)
def rangeD (h : ℕ) : ℕ := ⌈Real.exp (rangeLog h:ℝ)⌉₊

theorem cutoff_log (d : rangeD h ≤ D) :
    (rangeLog h:ℝ) ≤ Real.log D := by
  have le : Real.exp (rangeLog h:ℝ) ≤ (D:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr d)
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le le)).mpr le

theorem cutoff_two (d : rangeD h ≤ D) : 2 ≤ Real.log D := by
  have h₂ : 2 ≤ rangeLog h := by unfold rangeLog; omega
  exact (show (2:ℝ) ≤ rangeLog h by exact_mod_cast h₂).trans (cutoff_log d)

theorem log_floor (d : rangeD h ≤ D) :
    Real.log D ≤ (⌊(Real.log D)^2⌋₊:ℝ) := by
  have p := cutoff_two d
  have q := Nat.lt_floor_add_one ((Real.log D)^2)
  nlinarith

theorem palette_log (hp : 2 ≤ Real.log D) (hl : (l:ℝ) ≤ Real.log D)
    (hf : fixed = true → I.card ≤ m+1 ∧ (m:ℝ) ≤ Real.sqrt (Real.log D)) :
    (paletteSize fixed I l:ℝ) ≤ 22*Real.log D := by
  unfold paletteSize
  split
  · rename_i f
    obtain ⟨hi,hm⟩ := hf f
    have hc : (I.card:ℝ) ≤ m + (1:ℝ) := by exact_mod_cast hi
    have hs : Real.sqrt (Real.log D) ≤ Real.log D :=
      Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
    push_cast
    linarith
  push_cast
  linarith

theorem large_slots (hm : rangeM h ≤ m) (hl : (l:ℝ) ≤ Real.sqrt m) (I : Finset (Fin D)) :
    factor h*(2*paletteSize false I l+5) ≤ m+1 := by
  have fb := factor_pos h
  have fp : (3:ℝ) ≤ factor h := by exact_mod_cast fb
  have sq : (49*(factor h:ℝ))^2 ≤ m := by unfold rangeM at hm; exact_mod_cast hm
  have lb := Real.le_sqrt_of_sq_le sq
  have p : 1 ≤ Real.sqrt m := by linarith
  have a : (2:ℝ)*paletteSize false I l+5 ≤ 49*Real.sqrt m := by
    simp only [paletteSize,Bool.false_eq_true,if_false]
    push_cast
    linarith
  have z := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (factor h))
  have k := mul_le_mul_of_nonneg_right lb (Real.sqrt_nonneg (m:ℝ))
  have eq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)
  have real : (factor h:ℝ)*(2*paletteSize false I l+5) ≤ m := by nlinarith only [z,k,eq]
  exact (show factor h*(2*paletteSize false I l+5) ≤ m by exact_mod_cast real).trans (Nat.le_succ _)

theorem layer_threshold (d : rangeD h ≤ D) (bp : (b:ℝ) ≤ 22*Real.log D) :
    2*factor h*(bans h b 0+6) ≤ ⌊(Real.log D)^2⌋₊ := by
  have hp := cutoff_two d
  have hc := cutoff_log d
  have pc : (1:ℝ) ≤ Real.log D := by linarith
  have p : (b:ℝ)+h+12 ≤ ((h:ℝ)+34)*Real.log D := by
    nlinarith only [bp,pc,mul_le_mul_of_nonneg_left pc (Nat.cast_nonneg (α:=ℝ) h)]
  have q : ((h:ℝ)+2)*(b+h+12)+6 ≤ ((h+2:ℝ)*(h+34)+6)*Real.log D := by
    linarith only [pc,mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ (h:ℝ)+2)]
  have le := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2*(factor h:ℝ))
  have ub := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ Real.log D)
  unfold rangeLog at ub
  apply Nat.le_floor
  unfold bans
  rw [Nat.sub_zero]
  push_cast at ub ⊢
  linarith only [hp,le,ub]

end
end V6.Joint
