import V6.LevelBounds
import V6.DExceptLong
import V6.DSpend
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}

/-- The inside targets missed by the protected paths for c ending at t. -/
def available (P : Color V D) (x t : V) (c : Fin D) (R : Finset (Fin D)) :=
  R.filter fun i => P.record x i c ≠ some t

def eligible (P : Color V D) (x t : V) (c : Fin D) (R : Finset (Fin D)) :=
  R.card < 3 * (available P x t c R).card

theorem determined (hr : 0 < R.card) (ht : ¬ eligible P x t c R)
    (hu : ¬ eligible P x u c R) : t = u := by
  by_contra ne
  have sub : R ⊆ available P x t c R ∪ available P x u c R := by
    intro i hi
    by_cases h : P.record x i c = some t
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,by simp [h,ne]⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  unfold eligible at ht hu
  omega

theorem move_link (b : P.Blank x y) (hd : P.deg x y v ≤ D) (mv : P.Moves x y v Kᶜ)
    (hi : i ∉ K) (hc : c ∉ K) (mi : P.miss x i) (mc : P.miss v c) :
    P.link i c x v := by
  obtain ⟨Q,g,ag,_⟩ := mv.get b hd
  have im : i ∈ Kᶜ := mem_compl.mpr hi
  have cm : c ∈ Kᶜ := mem_compl.mpr hc
  exact ag.symm.link im cm (g.block.linked g.ne g.empty ((ag.miss im).mp mi) ((ag.miss cm).mp mc))

theorem regular_outside (b : P.Blank x y) (hd : P.deg x y v ≤ D)
    (mv : P.Moves x y v Kᶜ) (vx : v ≠ x) (mc : P.miss v c) (hc : c ∉ K)
    (rc : R ⊆ P.missing x) (sparse : 3 * (R ∩ K).card ≤ R.card) :
    ¬ P.miss x c ∧ ¬ eligible P x v c R := by
  have n : ¬ P.miss x c := by
    obtain ⟨Q,g,ag,_⟩ := mv.get b hd
    exact fun m => g.block.disj g.ne g.empty ((ag.miss (mem_compl.mpr hc)).mp m)
      ((ag.miss (mem_compl.mpr hc)).mp mc)
  refine ⟨n,?_⟩
  have sub : available P x v c R ⊆ R ∩ K := by
    intro i hi
    obtain ⟨ir,ni⟩ := mem_filter.mp hi
    refine mem_inter.mpr ⟨ir,?_⟩
    by_contra ik
    have mi := mem_missing.mp (rc ir)
    exact ni (record_of mi n vx (move_link b hd mv ik hc mi mc) mc)
  unfold eligible
  have := card_le_card sub
  omega

theorem ineligible_at_y (b : P.Blank x y) (mc : P.miss y c) (rc : R ⊆ P.missing x) :
    ¬ eligible P x y c R := by
  have n : ¬ P.miss x c := fun m => b.block.disj b.ne b.empty m mc
  have zero : available P x y c R = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨i,hi⟩
    obtain ⟨ir,g⟩ := mem_filter.mp hi
    have mi := mem_missing.mp (rc ir)
    exact g (record_of mi n b.ne.symm (b.block.linked b.ne b.empty mi mc) mc)
  simp [eligible,zero]

end
end V6.Joint
