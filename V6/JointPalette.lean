import V6.JointKept
import V6.JointEtaFixed

/-! Section 7. At each retained destination a single default palette
and one alternative per color of that palette suffice. -/
namespace V6.Joint
open Color Graph Graph.Chain Real Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] {D l : ℕ} {G : Graph V} {P : Color V D} {x y u v w t : V}
  {I K : Finset (Fin D)} {g e : Fin D} {fixed : Bool} {X : Finset V}

def paletteSize (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) : ℕ :=
  (if fixed then I.card else 8+l) + (11+2*l)

omit [Fintype V] in
theorem Allowed.size (p : Allowed P x y v fixed I l K) :
    K.card ≤ paletteSize fixed I l := by
  have cnt := card_sdiff_add_card_inter K (P.missing x)
  have inc : (K ∩ P.missing x).card ≤ if fixed then I.card else 8+l := by
    cases fixed
    · exact p.ins rfl
    · apply card_le_card
      intro i hi
      obtain ⟨h,mx⟩ := mem_inter.mp hi
      exact of_not_not fun no => disjoint_left.mp p.reserve h (mem_sdiff.mpr ⟨mx,no⟩)
  have := p.out
  unfold paletteSize
  omega

structure Plan (P : Color V D) (x y : V) (e : Fin D) (fixed : Bool)
    (I : Finset (Fin D)) (l : ℕ) (X : Finset V) where
  H : V → Fin D → Finset (Fin D)
  good : ∀ v ∈ X, ∀ g, regular P x y v fixed I l g →
    Allowed P x y v fixed I l (H v g) ∧ g ∉ H v g
  size : ∀ v ∈ X, (univ.biUnion (H v)).card ≤
    paletteSize fixed I l * (1 + paletteSize fixed I l)

omit [Fintype V] in
private theorem one_plan (base : Allowed P x y v fixed I l K) :
    ∃ H : Fin D → Finset (Fin D),
      (∀ g, regular P x y v fixed I l g → Allowed P x y v fixed I l (H g) ∧ g ∉ H g) ∧
      (univ.biUnion H).card ≤ paletteSize fixed I l * (1 + paletteSize fixed I l) := by
  let H (g : Fin D) :=
    if g ∈ K then
      if r : regular P x y v fixed I l g then r.choose else K
    else K
  have allowed (g) : Allowed P x y v fixed I l (H g) := by
    unfold H
    split
    · split
      · rename_i r
        exact r.choose_spec.1
      · exact base
    · exact base
  refine ⟨H,fun g r => ⟨allowed g,?_⟩,?_⟩
  · unfold H
    split
    · exact r.choose_spec.2
    · assumption
  · have sub : univ.biUnion H ⊆ K ∪ K.biUnion H := by
      intro c hc
      obtain ⟨g,_,cm⟩ := mem_biUnion.mp hc
      by_cases k : g ∈ K
      · exact mem_union_right _ (mem_biUnion.mpr ⟨g,k,cm⟩)
      · exact mem_union_left _ (by simpa [H,k] using cm)
    let b := paletteSize fixed I l
    have card : (K.biUnion H).card ≤ b*b := by
      calc
        _ ≤ ∑ g ∈ K, (H g).card := card_biUnion_le
        _ ≤ ∑ _g ∈ K, b := sum_le_sum fun g _ => (allowed g).size
        _ = K.card*b := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ base.size
    rw [Nat.mul_add,Nat.mul_one]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add base.size card))

def makePlan (blank : P.Blank x y) (e : Fin D)
    (sub : X ⊆ candidates P x y e fixed I l) : Plan P x y e fixed I l X := by
  have find (v) (hv : v ∈ X) := one_plan (candidate_move blank (sub hv)).choose_spec
  let H (v) := if h : v ∈ X then (find v h).choose else fun _ => ∅
  refine ⟨H,?_,?_⟩
  · intro v hv
    unfold H
    rw [dif_pos hv]
    exact (find v hv).choose_spec.1
  · intro v hv
    unfold H
    rw [dif_pos hv]
    exact (find v hv).choose_spec.2

def plan_primed (G : Graph V) (blank : P.Blank x y) (e : Fin D) (fixed : Bool)
    (I : Finset (Fin D)) (l : ℕ) :
    Plan P x y e fixed I l (primed G P x y e fixed I l) :=
  makePlan blank e fun _ hv => (mem_filter.mp (mem_filter.mp hv).1).1

end
end V6.Joint