import V6.FreeGap
import V6.FreeGapCard
import V6.FSavingPoint

/-! The graph version of the missing-color count and its identification
with the supported-color set of the first-loss inequality. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y z t v : V}
    {a c e : Fin D} {F : Finset (Fin D)} {S : Finset V} {W : V → Finset (Fin D)}

open Graph Graph.Chain
variable {G : Graph V}

omit [Fintype V] in
theorem strong_eq_R (P : Color V D) (x : V) (e : Fin D) (S : Finset V) :
    strong P x e S = Saving.R P x e S ((P.missing x).card - 2) := by
  ext c
  constructor
  · intro hc
    obtain ⟨z,hz,hc⟩ := mem_biUnion.mp hc
    exact mem_filter.mpr ⟨(mem_filter.mp hc).1,z,hz,(mem_filter.mp hc).2⟩
  · intro hc
    obtain ⟨out,z,hz,hc⟩ := mem_filter.mp hc
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨out,hc⟩⟩

theorem Z_missing_p (f : Frame G P x y) (hz : z ∈ Z P x y e) :
    (P.missing z).card = G.p D z := by
  obtain ⟨_,a,ea,_⟩ := (mem_filter.mp hz).2
  have nx : z ≠ x := by rintro rfl; exact f.B.empty ⟨_,P.symm ea⟩
  have ny : z ≠ y := (adj_ne (P := P) ⟨a,ea⟩).symm
  rw [missing_card_other nx ny,f.deg,Graph.p]

theorem strong_marks_p (f : Frame G P x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) :
    (strong P x e (P.marks x y)).card = ∑ z ∈ P.marks x y, G.p D z := by
  rw [strong_marks f.B he hk]
  exact sum_congr rfl fun _ hz => Z_missing_p f (marks_Z P x y e hz)

/-- On marks only, lowering the threshold from k-1 to k-2 has no effect. -/
theorem R_marks_p (f : Frame G P x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) {n : ℕ}
    (hn : (P.missing x).card - 2 ≤ n) (ht : n ≤ (P.missing x).card - 1) :
    (Saving.R P x e (P.marks x y) n).card = ∑ z ∈ P.marks x y, G.p D z := by
  rw [← strong_marks_p f he hk]
  apply congrArg Finset.card
  ext c
  constructor
  · intro hc
    obtain ⟨out,z,hz,hc⟩ := mem_filter.mp hc
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨out,hn.trans hc⟩⟩
  · intro hc
    obtain ⟨z,hz,hc⟩ := mem_biUnion.mp hc
    obtain ⟨out,b⟩ := mark_N f.B he hz (strongAt_miss hk hc)
    exact mem_filter.mpr ⟨out,z,hz,ht.trans b⟩

theorem freegap_graph (f : Frame G P x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) (hw : ∀ z ∈ Z P x y e, FailsAt P x y e z (W z))
    {β : ℝ} (hb : 1/4 ≤ β) :
    (∑ z ∈ Z P x y e, (β * G.p D z + ((W z \ P.missing z).card : ℝ) / 4)) ≤
      β * (Saving.R P x e (Z P x y e) ((P.missing x).card - 2)).card +
      (β+1/4) * (Z P x y e \ P.marks x y).card := by
  rw [← strong_eq_R]
  refine le_trans (le_of_eq ?_) (freegap f.B he hk hw hb)
  exact sum_congr rfl fun z hz => by rw [Z_missing_p f hz]

end
end V6.DCount
