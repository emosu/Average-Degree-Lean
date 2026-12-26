import V6.JointFourCount

/-! Number of selected regular edges of one color, including the cost
of counting both directions. -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D : ℕ} {P : Color V D} {x y z w v t u : V}
    {i j k c δ : Fin D} {K R : Finset (Fin D)} {E : Finset (V × V)}

variable {b r : ℕ} {B L : V × V → Finset (Fin D)} {label : V × V → Fin D}

theorem heavy_unique (size : ∀ p ∈ E, (B p).card ≤ b)
    (cover : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → ∀ i ∈ L p, ∀ j ∈ L q,
      i ≠ j → j ∈ B p ∨ i ∈ B q) :
    (E.filter fun p => b+1 < (L p).card).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨ep,mp⟩ := mem_filter.mp hp
  obtain ⟨eq,mq⟩ := mem_filter.mp hq
  by_contra ne
  have no : ¬ L p ⊆ B q := fun sub => by
    have := (card_le_card sub).trans (size q eq)
    omega
  obtain ⟨i,hi,ni⟩ := not_subset.mp no
  have sub : L q ⊆ insert i (B p) := by
    intro j hj
    by_cases ji : j=i
    · exact mem_insert.mpr (.inl ji)
    exact mem_insert.mpr (.inr ((cover p ep q eq ne i hi j hj (Ne.symm ji)).resolve_right ni))
  have := (card_le_card sub).trans (card_insert_le _ _)
  have := size p ep
  omega

variable [Fintype V]

theorem edge_count (h : P.Blank x y) (hd : ∀ z, P.deg x y z ≤ D)
    (cc : ¬ P.miss x c) (oriented : Oriented E)
    (sub : R ⊆ P.missing x) (space : 4*r+3 ≤ R.card)
    (all : ∀ p ∈ E, P.edge p.1 p.2 c ∧ p.2 ≠ x ∧ P.miss p.2 (label p) ∧
      P.Moves x y p.1 (B p)ᶜ ∧ c ∉ B p ∧ label p ∉ B p ∧ (R ∩ B p).card ≤ r)
    (size : ∀ p ∈ E, (B p).card ≤ b)
    (cover : ∀ p ∈ E, ∀ q ∈ E, label p ≠ label q →
      label q ∈ B p ∨ label p ∈ B q) :
    (E.image label).card ≤ 2*b+1 ∧ E.card ≤ 3*(E.image label).card := by
  refine ⟨labels_bound size cover,edges_bound E label ?_⟩
  intro i _
  refine occurrences (B:=B) (δ:=i) h hd cc ?_ sub space ?_
  · exact fun p hp hq => oriented p (mem_filter.mp hp).1 (mem_filter.mp hq).1
  intro p hp
  obtain ⟨he,eq⟩ := mem_filter.mp hp
  rw [← eq]
  exact all p he

def orient (A : Finset (V × V)) :=
  A.filter fun p => (p.2,p.1) ∉ A ∨ Fintype.equivFin V p.1 < Fintype.equivFin V p.2

theorem orient_prop (A : Finset (V × V)) : Oriented (orient A) := by
  intro p hp hq
  obtain ⟨ep,hp⟩ := mem_filter.mp hp
  obtain ⟨eq,hq⟩ := mem_filter.mp hq
  exact (lt_asymm (hp.resolve_left (not_not.mpr eq))) (hq.resolve_left (not_not.mpr ep))

theorem orient_all (A : Finset (V × V)) (p) (hp : p ∈ A) (ne : p.1 ≠ p.2) :
    p ∈ orient A ∨ (p.2,p.1) ∈ orient A := by
  by_cases h : (p.2,p.1) ∈ A
  · rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne ne) with u|u
    · exact .inl (mem_filter.mpr ⟨hp,.inr u⟩)
    exact .inr (mem_filter.mpr ⟨h,.inr u⟩)
  exact .inl (mem_filter.mpr ⟨hp,.inl h⟩)

end
end V6.Joint
