import V6.AsChoiceFixed
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint FailWalk DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n k N M : ℕ} {P : Color V D} {G : Graph V}
    {x y v t : V} {e : Fin D} {A I : Finset (Fin D)} {ε : ℝ}


theorem partition (h : P.Blank x y) {Z : Finset V} (edge : ∀ z ∈ Z, P.adj y z)
    (sub : P.marks x y ⊆ Z) :
    (P.destSet x y Z).card + Z.card = D := by
  let B := univ.filter fun i => ∃ z ∈ Z, P.edge y z i
  have present (i) (hi : i ∈ B) : ∃ z ∈ Z, P.edge y z i := (mem_filter.mp hi).2
  have bc : B.card = Z.card := by
    apply card_bij (fun i hi => (present i hi).choose)
    · exact fun i hi => (present i hi).choose_spec.1
    · intro i hi j hj he
      have e := (present i hi).choose_spec.2
      rw [he] at e
      exact P.uniq e (present j hj).choose_spec.2
    · intro z hz
      obtain ⟨i,ei⟩ := edge z hz
      have hi : i ∈ B := mem_filter.mpr ⟨mem_univ _,z,hz,ei⟩
      exact ⟨i,hi,P.det (present i hi).choose_spec.2 ei⟩
  have atX (i) (hi : i ∈ Bᶜ) : P.sees x i := by
    by_contra g
    have ey : P.sees y i := by
      by_contra n
      exact h.block.disj h.ne h.empty g n
    obtain ⟨z,e⟩ := ey
    have hz := sub (mem_filter.mpr ⟨mem_univ z,i,g,e⟩)
    exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,z,hz,e⟩)
  have dc : Bᶜ.card = (P.destSet x y Z).card := by
    apply card_bij (fun i hi => (atX i hi).choose)
    · intro i hi
      refine mem_filter.mpr ⟨mem_univ _,i,(atX i hi).choose_spec,?_⟩
      exact fun z hz e => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,z,hz,e⟩)
    · intro i hi j hj he
      have e := (atX i hi).choose_spec
      rw [he] at e
      exact P.uniq e (atX j hj).choose_spec
    · intro v hv
      obtain ⟨i,e,hs⟩ := (mem_filter.mp hv).2
      have hi : i ∈ Bᶜ := by
        apply mem_compl.mpr
        intro h'
        obtain ⟨z,hz,e'⟩ := present _ h'
        exact hs z hz e'
      exact ⟨i,hi,P.det (atX i hi).choose_spec e⟩
  rw [← dc,← bc,add_comm,card_add_card_compl,Fintype.card_fin]


theorem size_partition (h : P.Blank x y) (e : Fin D) (I : Finset (Fin D)) (l : ℕ)
    (fixed : Bool) :
    (candidates P x y e fixed I l).card +
      (P.failures x y e fixed (P.missing x) I l).card +
      (if fixed then (P.missing x).card else 0) = D := by
  let Z := P.failures x y e fixed (P.missing x) I l
  have edge (z) (hz : z ∈ Z) : P.adj y z := by
    obtain ⟨a,ha,_⟩ := (mem_filter.mp hz).2
    exact ⟨_,ha⟩
  cases fixed with
  | false => exact partition h edge (marks_subset_failures _ _ _ _ _ _ _)
  | true =>
    have e' (z) (hz : z ∈ Z ∪ P.marks x y) : P.adj y z := by
      rcases mem_union.mp hz with h|h
      · exact edge _ h
      obtain ⟨i,_,ei⟩ := (mem_filter.mp h).2
      exact ⟨i,ei⟩
    have dz : Disjoint Z (P.marks x y) := by
      refine disjoint_left.mpr ?_
      intro z hz m
      obtain ⟨i,mi,ei⟩ := (mem_filter.mp m).2
      obtain ⟨a,ea,_,u⟩ := (mem_filter.mp hz).2
      obtain rfl := P.uniq ea ei
      exact u.elim Bool.noConfusion (fun k => k (mem_missing.mpr mi))
    have eq : P.destSet x y (Z ∪ P.marks x y) = P.destSet x y Z := by
      ext v
      simp only [destSet,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨i,hi,p⟩
        exact ⟨i,hi,fun z hz => p z (mem_union_left _ hz)⟩
      rintro ⟨i,hi,p⟩
      refine ⟨i,hi,?_⟩
      intro z hz ei
      rcases mem_union.mp hz with m|m
      · exact p z m ei
      obtain ⟨j,mj,ej⟩ := (mem_filter.mp m).2
      exact mj ⟨_,(P.uniq ei ej) ▸ hi⟩
    have u := partition h e' subset_union_right
    rw [eq,card_union_of_disjoint dz,marks_card h,← add_assoc] at u
    exact u

theorem z_sub (f : Frame G P x y) (e : Fin D) (A I : Finset (Fin D)) (l : ℕ)
    (fixed : Bool) : P.failures x y e fixed A I l ⊆ G.N y := by
  intro t ht
  obtain ⟨a,ha,_⟩ := (mem_filter.mp ht).2
  exact mem_N.mpr (f.edge ha)

end
end V6.Asym