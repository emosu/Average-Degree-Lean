import V6.ForcedBounds

/-! Each color goes to a unique failure or to a unique destination.
Here Z includes the marks, as in the unbounded range. -/
namespace V6.Color
open Finset Loss
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y : V}
    {η : Fin D} {A : Finset (Fin D)} {Z : Finset V} {W : V → Finset (Fin D)}

/-- A color missing at y gives a direct destination. A color present at
y gives a destination exactly when the corresponding neighbor succeeds. -/
def destSet (P : Color V D) (x y : V) (Z : Finset V) :=
  univ.filter fun v => ∃ i, P.edge x v i ∧ ∀ z ∈ Z, ¬ P.edge y z i

theorem destSet_card (h : Fails P x y η false A A Z W)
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
      obtain ⟨i,ei,_⟩ := h.atZ z hz
      have hi : i ∈ B := mem_filter.mpr ⟨mem_univ _,z,hz,ei⟩
      exact ⟨i,hi,P.det (present i hi).choose_spec.2 ei⟩
  have atX (i) (hi : i ∈ Bᶜ) : P.sees x i := by
    by_contra g
    have ey : P.sees y i := by
      by_contra n
      exact h.blank.block.disj h.blank.ne h.blank.empty g n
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

theorem destSet_rate
    (Z : Space P x y → Finset V) (W : Space P x y → V → Finset (Fin D))
    (H : ∀ Q, Fails Q.val x y η false A A (Z Q) (W Q))
    (sub : ∀ Q : Space P x y, Q.val.marks x y ⊆ Z Q) :
    mean (fun Q : Space P x y => ((Q.val.destSet x y (Z Q)).card : ℝ)) / D =
      1 - mean (fun Q => ((Z Q).card : ℝ)) / D := by
  have d : (0:ℝ) < D := by exact_mod_cast (Nat.zero_le _).trans_lt η.isLt
  have n : (0:ℝ) < Fintype.card (Space P x y) := by exact_mod_cast Fintype.card_pos
  rw [eq_sub_iff_add_eq, ← add_div,mean,mean,← add_div,← sum_add_distrib]
  simp_rw [← Nat.cast_add, fun Q => destSet_card (H Q) (sub Q)]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ n.ne',div_self d.ne']

end
end V6.Color
