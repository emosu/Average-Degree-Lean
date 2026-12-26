import V6.DFan

/-! The final-choice argument used for both mixed and outside labels.
Each admissible last sweep must fail at its protected endpoint. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
    {x y v t : V} {i m c : Fin D} {j : ℕ} {H K : Finset (Fin D)}

omit [Fintype V] in
theorem off_missing (off : Row.Off P Q x H) : Q.missing x = P.missing x := by
  ext k
  simp only [mem_missing,miss,sees,off.star]

private theorem forced_last (h : P.Blank x y) (off : Row.Off P Q x H)
    (adj : P.adj x v) (mv : P.Moves x y v Kᶜ) (dj : Disjoint K (insert i (insert c H)))
    (tx : t ≠ x) (ei : Q.edge v t i) (it : i ∈ P.missing x)
    (mt : Q.miss t c) (cx : c ∉ P.missing x)
    (mx : m ∈ P.missing x) (mk : m ∉ K) (mi : m ≠ i) :
    Q.record x m c = some t := by
  have ms := mem_missing.mp ((off_missing off).symm ▸ mx : m ∈ Q.missing x)
  have cs : ¬ Q.miss x c := fun e => cx ((off_missing off) ▸ mem_missing.mpr e)
  refine record_of ms cs tx ?_ mt
  by_contra n
  have ic : i ≠ c := by rintro rfl; exact cx it
  have eq : (Q.sweep x m c).edge v t i := (sweep_fixed mi.symm ic).mpr ei
  have st : (Q.sweep x m c).miss t m := (off_path n).2.mpr mt
  let S := ({i,m,c} : Finset (Fin D))
  have si : i ∈ S := by simp [S]
  have sm : m ∈ S := by simp [S]
  have sc : c ∈ S := by simp [S]
  have ds : Disjoint K (H ∪ S) := by
    apply disjoint_left.mpr
    intro l hl g
    have a := disjoint_left.mp dj hl
    simp only [S,mem_union,mem_insert,mem_singleton] at a g
    rcases g with g|rfl|rfl|rfl <;> first | contradiction | tauto
  exact fan_stop h adj mv (off.join (Row.Off.sweep Q x sm sc)) ds tx eq it st mx
    (mem_union_right _ si) (mem_union_right _ sm)

theorem final_choice (h : P.Blank x y) (off : Row.Off P Q x H)
    (can : Can P x y v j (insert i (insert c H)))
    (tx : t ≠ x) (ei : Q.edge v t i) (it : i ∈ P.missing x)
    (mt : Q.miss t c) (cx : c ∉ P.missing x) :
    (P.missing x).card - 1 - j ≤ N Q x c t ∧
      (N Q x c t = (P.missing x).card - 1 - j → Q.record x i c ≠ some t) := by
  obtain ⟨adj,K,dj,kj,mv⟩ := can
  let S := (P.missing x).filter fun m => Q.record x m c = some t
  have ns : N Q x c t = S.card := by rw [N,off_missing off]
  have sub : P.missing x ⊆ (K ∩ P.missing x) ∪ insert i S := by
    intro m mx
    by_cases mk : m ∈ K
    · exact mem_union_left _ (mem_inter.mpr ⟨mk,mx⟩)
    apply mem_union_right
    apply mem_insert.mpr
    by_cases mi : m = i
    · exact .inl mi
    exact .inr (mem_filter.mpr ⟨mx,forced_last h off adj mv dj tx ei it mt cx mx mk mi⟩)
  have ck := (card_le_card sub).trans (card_union_le _ _)
  rw [ns]
  constructor
  · have := card_insert_le i S
    omega
  · intro eq hi
    have inside : i ∈ S := mem_filter.mpr ⟨it,hi⟩
    rw [insert_eq_of_mem inside] at ck
    have hp := card_pos.mpr (show S.Nonempty from ⟨i,inside⟩)
    omega
end
end V6.DCount
