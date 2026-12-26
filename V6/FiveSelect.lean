import V6.FivePair
import V6.ForkCommon

/-! Six paths would yield an infeasible incidence count. -/
namespace V6.Five
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {K : Finset (Fin D)} {x y z : V} {e a : Fin D}

/-- Paths are counted as ordered pairs of vertices w,t. Their colors
are unique by properness and are not part of the count. -/
def paths (G : Graph V) (P : Color V D) (K : Finset (Fin D)) (x y z : V) :=
  (univ : Finset (V × V)).filter (fun wt => ∃ c, Path G P K x y z wt.1 wt.2 c)

theorem sixPaths (h : Base G P K x y z e) (hp : 6 ≤ (paths G P K x y z).card) :
    ∃ (M : Fin 6 → Finset (Fin D)) (d : Fin 6 → ℕ)
      (charged : Fin 6 → Fin 6 → Fin D → Prop),
      (∀ i, M i ⊆ K) ∧
      (∀ i j k r, i ≠ j → i ≠ k → r ∈ M j → r ∈ M k →
        charged i j r → charged i k r → j = k) ∧
      (∀ i j, i ≠ j → ∀ r s, r ∈ M i ∩ M j → s ∈ M i ∩ M j →
        ¬ charged i j r → ¬ charged j i r → ¬ charged i j s → ¬ charged j i s → r = s) ∧
      (∀ i, K.card ≤ (M i).card + d i ∧ 3 * d i < D) := by
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq hp
  let F := (equivFinOfCardEq sz).symm
  let w := fun i => (F i).val.1
  let t := fun i => (F i).val.2
  have ps (i) : ∃ c, Path G P K x y z (w i) (t i) c :=
    (mem_filter.mp (sub (F i).property)).2
  let c := fun i => (ps i).choose
  have p (i) : Path G P K x y z (w i) (t i) (c i) := (ps i).choose_spec
  have wi : Function.Injective w := by
    intro i j eq
    by_contra ne
    exact sep h (p i) (p j) (fun g => ne (F.injective (Subtype.ext g))) eq
  have ti : Function.Injective t := by
    intro i j eq
    by_contra ne
    exact (lowFork Arms.lemma_3_3 h (p i) (p j) (wi.ne ne)).1 eq
  let M := fun i => J K P (t i)
  let charged := fun i j r => r ∈ M i ∧ P.link (c i) r (t i) (t j)
  refine ⟨M,fun i => G.deg (t i),charged,fun _ => inter_subset_left,?_,?_,
    fun i => ⟨(p i).many h,(p i).low⟩⟩
  · intro i j k r ij ik rj rk gij gik
    have mi := (mem_J.mp gij.1).2
    have mj := (mem_J.mp rj).2
    have mk := (mem_J.mp rk).2
    have ne : c i ≠ r := fun eq => mi ⟨_,eq ▸ P.symm (p i).ec⟩
    have alt := third ne (ti.ne ij) (.inr mi) (.inr mj) (.inr mk) gij.2 gik.2
    exact (ti (alt.resolve_left (ti.ne ik.symm))).symm
  · intro i j ij r s hr hs a1 a2 a3 a4
    exact uncharged Arms.lemma_3_3 h (p i) (p j) (wi.ne ij) hr hs
      (fun l => a1 ⟨(mem_inter.mp hr).1,l⟩)
      (fun l => a2 ⟨(mem_inter.mp hr).2,l⟩)
      (fun l => a3 ⟨(mem_inter.mp hs).1,l⟩)
      (fun l => a4 ⟨(mem_inter.mp hs).2,l⟩)

/-- Conditions of Section 3.3 at a marked vertex. -/
theorem start (crit : G.Critical D) (large : 34 ≤ D) (small : 3 * G.deg x < D)
    (frame : Frame G P x y) (my : P.miss y e)
    (ea : P.edge y z a) (ma : P.miss x a) :
    Base G P (insert e (P.missing x)) x y z e := by
  have ne : e ∉ P.missing x := fun h =>
    frame.B.block.disj frame.B.ne frame.B.empty (mem_missing.mp h) my
  refine ⟨crit,frame,mem_insert_self _ _,?_,my,?_,
    ⟨a,mem_insert_of_mem (mem_missing.mpr ma),ea⟩,?_,large⟩
  · intro i hi ni
    exact mem_missing.mp ((mem_insert.mp hi).resolve_left ni)
  · rintro rfl
    exact frame.B.empty ⟨_,P.symm ea⟩
  · rw [card_insert_of_not_mem ne,
      missing_card_start frame.B.empty ((frame.deg x).le.trans (crit.cap x)),frame.deg]
    omega

end
end V6.Five
