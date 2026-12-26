import V6.DDest

/-! The failures, witnesses and colors with at least k-2 common endpoints
in one coloring. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y z t v : V}
    {a c e : Fin D} {F : Finset (Fin D)} {S : Finset V} {W : V → Finset (Fin D)}

def FailsAt (P : Color V D) (x y : V) (e : Fin D) (z : V) (F : Finset (Fin D)) : Prop :=
  ∃ a, P.edge y z a ∧ Row.UniformWitness P x y a e F ∧
    (¬ P.miss x a → ¬ ∃ c d, c ≠ d ∧ FreeAbs P x z e c ∧ FreeAbs P x z e d)

def Z (P : Color V D) (x y : V) (e : Fin D) : Finset V :=
  univ.filter fun z => ∃ F, FailsAt P x y e z F

theorem choose_W (P : Color V D) (x y : V) (e : Fin D) :
    ∃ W : V → Finset (Fin D), ∀ z ∈ Z P x y e, FailsAt P x y e z (W z) := by
  have eW (z) (hz : z ∈ Z P x y e) := (mem_filter.mp hz).2
  exact ⟨fun z => if h : z ∈ Z P x y e then (eW z h).choose else ∅, by
    intro z hz
    simp only [dif_pos hz]
    exact (eW z hz).choose_spec⟩

theorem marks_Z (P : Color V D) (x y : V) (e : Fin D) : P.marks x y ⊆ Z P x y e := by
  intro z hz
  obtain ⟨a,ma,ea⟩ := (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨mem_univ _,∅,a,ea,.inl ⟨ma,rfl⟩,fun n => (n ma).elim⟩

theorem FailsAt.empty (hw : FailsAt P x y e z F) (m : z ∈ P.marks x y) : F = ∅ := by
  obtain ⟨a,ha,hu,_⟩ := hw
  obtain ⟨b,mb,hb⟩ := (mem_filter.mp m).2
  cases P.uniq ha hb
  exact (hu.resolve_right fun g => mb g.1).2

omit [Fintype V] in
theorem FailsAt.card (hw : FailsAt P x y e z F) : F.card ≤ 2 := by
  obtain ⟨a,_,⟨_,rfl⟩|⟨_,_,_,small,_⟩,_⟩ := hw
  · simp
  · exact small

def strongAt (P : Color V D) (x z : V) (e : Fin D) : Finset (Fin D) :=
  (P.outside x e).filter fun c => (P.missing x).card - 2 ≤ N P x c z

def strong (P : Color V D) (x : V) (e : Fin D) (S : Finset V) : Finset (Fin D) :=
  S.biUnion fun z => strongAt P x z e

omit [Fintype V] in
theorem strong_sub (P : Color V D) (x : V) (e : Fin D) (S : Finset V) :
    strong P x e S ⊆ P.outside x e := by
  intro c hc
  obtain ⟨z,_,k⟩ := mem_biUnion.mp hc
  exact (mem_filter.mp k).1

omit [Fintype V] in
theorem strong_bound (P : Color V D) (x : V) (e : Fin D) (S : Finset V) :
    (strong P x e S).card ≤ (P.outside x e).card := card_le_card (strong_sub P x e S)

omit [Fintype V] in
theorem strongAt_unique (hk : 13 ≤ (P.missing x).card)
    (hz : c ∈ strongAt P x z e) (ht : c ∈ strongAt P x t e) : z = t := by
  by_contra ne
  let f := fun v => (P.missing x).filter fun i => P.record x i c = some v
  have dj : Disjoint (f z) (f t) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    exact ne (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  have b := card_le_card (show f z ∪ f t ⊆ P.missing x from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dj] at b
  have bz : (P.missing x).card - 2 ≤ (f z).card := (mem_filter.mp hz).2
  have bt : (P.missing x).card - 2 ≤ (f t).card := (mem_filter.mp ht).2
  omega

omit [Fintype V] in
theorem strong_card (hk : 13 ≤ (P.missing x).card) (e : Fin D) (S : Finset V) :
    (strong P x e S).card = ∑ z ∈ S, (strongAt P x z e).card := by
  apply card_biUnion
  intro z _ t _ ne
  exact disjoint_left.mpr fun _ hz ht => ne (strongAt_unique hk hz ht)

omit [Fintype V] in
theorem strongAt_miss (hk : 13 ≤ (P.missing x).card) :
    strongAt P x z e ⊆ P.missing z := by
  intro c hc
  have b : 0 < N P x c z := lt_of_lt_of_le (by omega) (mem_filter.mp hc).2
  obtain ⟨i,hi⟩ := card_pos.mp b
  exact mem_missing.mpr (record_spec (mem_filter.mp hi).2).2.2

omit [Fintype V] in
theorem strong_end (hk : 13 ≤ (P.missing x).card) (hc : c ∈ strong P x e S) :
    ∃! z, z ∈ S ∧ (P.missing x).card - 2 ≤ N P x c z ∧ P.miss z c := by
  obtain ⟨z,hz,sz⟩ := mem_biUnion.mp hc
  exact ⟨z,⟨hz,(mem_filter.mp sz).2,mem_missing.mp (strongAt_miss hk sz)⟩,
    fun _ ht => strongAt_unique hk (mem_filter.mpr ⟨(mem_filter.mp sz).1,ht.2.1⟩) sz⟩

end
end V6.DCount
