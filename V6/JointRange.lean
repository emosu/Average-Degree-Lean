import V6.JointRangeBase

/-! Uniform validity of the room hypotheses for a fixed number h of
layers. The thresholds are explicit, and independent of the underlying
vertex type, the coloring and the roots. -/
namespace V6.Joint
open Color Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D h m l b : ℕ} {P : Color V D} {x : V}
  {fixed : Bool} {I R : Finset (Fin D)}

theorem range_of_size (hD : rangeD h ≤ D)
    (hk : (P.missing x).card = m+1) (hl : (l:ℝ) ≤ Real.log D)
    (hf : fixed = true → R = P.missing x \ I ∧ I ⊆ P.missing x ∧ R.card=3 ∧
      (m:ℝ) ≤ Real.sqrt (Real.log D))
    (hu : fixed = false → R = P.missing x ∧ I = P.missing x ∧ rangeM h ≤ m ∧
      (l:ℝ) ≤ Real.sqrt m) :
    Range P x I R fixed l (paletteSize fixed I l) h ⌊(Real.log D)^2⌋₊ ∧
    paletteSize fixed I l + 1 ≤ ⌊(Real.log D)^2⌋₊ ∧
    Real.log D ≤ (⌊(Real.log D)^2⌋₊:ℝ) ∧ (paletteSize fixed I l:ℝ) ≤ 22*Real.log D := by
  have pb : (paletteSize fixed I l:ℝ) ≤ 22*Real.log D := by
    refine palette_log (m:=m) (cutoff_two hD) hl fun f => ?_
    obtain ⟨_,sub,_,s⟩ := hf f
    exact ⟨(card_le_card sub).trans_eq hk,s⟩
  have rg : Range P x I R fixed l (paletteSize fixed I l) h ⌊(Real.log D)^2⌋₊ := by
    refine ⟨?_,fun f => ⟨(hf f).1,(hf f).2.2.1⟩,?_,le_rfl,layer_threshold hD pb⟩
    · cases fixed
      · rw [(hu rfl).1]
      rw [(hf rfl).1]
      exact sdiff_subset
    · intro f
      obtain ⟨eq,_,low,step⟩ := hu f
      refine ⟨eq,?_⟩
      rw [f,eq,hk]
      exact large_slots low step I
  exact ⟨rg,rg.edge_threshold,log_floor hD,pb⟩

/-- A uniform formulation quantifying over graph vertex types in Type. -/
def range_property (h D m₀ : ℕ) : Prop :=
  ∀ (V : Type) (P : Color V D) (x : V) (m l : ℕ) (I R : Finset (Fin D)) (fixed : Bool),
    (P.missing x).card = m+1 → (l:ℝ) ≤ Real.log D →
    (fixed = true → R = P.missing x \ I ∧ I ⊆ P.missing x ∧ R.card=3 ∧
      (m:ℝ) ≤ Real.sqrt (Real.log D)) →
    (fixed = false → R = P.missing x ∧ I = P.missing x ∧ m₀ ≤ m ∧
      (l:ℝ) ≤ Real.sqrt m) →
    Range P x I R fixed l (paletteSize fixed I l) h ⌊(Real.log D)^2⌋₊ ∧
    paletteSize fixed I l + 1 ≤ ⌊(Real.log D)^2⌋₊ ∧
    Real.log D ≤ (⌊(Real.log D)^2⌋₊:ℝ) ∧ (paletteSize fixed I l:ℝ) ≤ 22*Real.log D

theorem range_thresholds (h : ℕ) :
    ∃ D₀ m₀ : ℕ, ∀ D ≥ D₀, range_property h D m₀ :=
  ⟨rangeD h,rangeM h,fun _ d _ _ _ _ _ _ _ _ => range_of_size d⟩

theorem eventually_range (h : ℕ) : ∀ᶠ D : ℕ in atTop, range_property h D (rangeM h) :=
  eventually_atTop.mpr ⟨rangeD h,fun _ d _ _ _ _ _ _ _ _ => range_of_size d⟩

end
end V6.Joint
