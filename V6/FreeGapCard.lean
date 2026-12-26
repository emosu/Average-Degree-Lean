import V6.FreeGapBase

/-! The two alternatives on the edge of a given color partition all colors. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y z t v : V}
    {a c e : Fin D} {F : Finset (Fin D)} {S : Finset V} {W : V → Finset (Fin D)}

theorem fail_color (h : P.Blank x y) :
    (∃ z ∈ Z P x y e, P.edge y z a) ↔ ¬ ∃ v ∈ longV P x y e, P.edge x v a := by
  constructor
  · rintro ⟨z,hz,ez⟩ ⟨v,hv,ev⟩
    obtain ⟨F,b,eb,hw,no⟩ := (mem_filter.mp hz).2
    obtain ⟨d,ed,ok⟩ := (mem_filter.mp hv).2
    cases P.uniq ez eb
    cases P.uniq ev ed
    have na : ¬ P.miss x a := fun ma => ma ⟨v,ev⟩
    rcases ok with my|s|⟨w,ew,fr⟩
    · exact my ⟨z,ez⟩
    · obtain ⟨_,fa,fe,cs,bad⟩ := hw.resolve_left fun g => na g.1
      exact bad (s F fa fe cs)
    · cases P.det ez ew
      exact no na fr
  intro no
  by_cases mx : P.miss x a
  · have sy : P.sees y a := by
      by_contra my
      exact h.block.disj h.ne h.empty mx my
    obtain ⟨z,ez⟩ := sy
    exact ⟨z,marks_Z P x y e (mem_filter.mpr ⟨mem_univ _,a,mx,ez⟩),ez⟩
  obtain ⟨v,ev⟩ := not_not.mp mx
  have nv : v ∉ longV P x y e := fun hv => no ⟨v,hv,ev⟩
  have sy : P.sees y a := by
    by_contra my
    exact nv (mem_filter.mpr ⟨mem_univ _,a,ev,.inl my⟩)
  obtain ⟨z,ez⟩ := sy
  have ns : ¬ Row.UniformSuccess P x y a e :=
    fun s => nv (mem_filter.mpr ⟨mem_univ _,a,ev,.inr (.inl s)⟩)
  obtain ⟨F,hw,_⟩ := Row.uniform_failure ns
  exact ⟨z,mem_filter.mpr ⟨mem_univ _,F,a,ez,hw,fun _ fr =>
    nv (mem_filter.mpr ⟨mem_univ _,a,ev,.inr (.inr ⟨z,ez,fr⟩)⟩)⟩,ez⟩

omit [Fintype V] in
private theorem incident_card (g : ∀ z ∈ S, P.adj x z) :
    (univ.filter fun a => ∃ z ∈ S, P.edge x z a).card = S.card := by
  symm
  apply card_bij (fun z hz => (g z hz).choose)
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,z,hz,(g z hz).choose_spec⟩
  · intro z hz t ht eq
    have q := (g z hz).choose_spec
    rw [eq] at q
    exact P.det q (g t ht).choose_spec
  · intro a ha
    obtain ⟨z,hz,e⟩ := (mem_filter.mp ha).2
    exact ⟨z,hz,P.uniq (g z hz).choose_spec e⟩

theorem Z_add_longV (h : P.Blank x y) (e : Fin D) :
    (Z P x y e).card + (longV P x y e).card = D := by
  have gz : ∀ z ∈ Z P x y e, P.adj y z := by
    intro z hz
    obtain ⟨_,a,ea,_⟩ := (mem_filter.mp hz).2
    exact ⟨a,ea⟩
  have gv : ∀ v ∈ longV P x y e, P.adj x v := by
    intro v hv
    obtain ⟨a,ea,_⟩ := (mem_filter.mp hv).2
    exact ⟨a,ea⟩
  rw [← incident_card gz,← incident_card gv]
  simp only [fail_color h]
  rw [add_comm,filter_card_add_filter_neg_card_eq_card,card_univ,Fintype.card_fin]

end
end V6.DCount
