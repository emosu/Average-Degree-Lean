import V6.SlotBase

/-! Picking single conversions before full preparations leaves at most
four additional colors to avoid at every step. Inside edge colors
are free exclusions for the corresponding single conversion. -/
namespace V6.Slot
open Finset
variable {α : Type} [DecidableEq α]

private theorem select {A R G : Finset α} {n : ℕ} {f : Finset α → Prop}
    (h : Offers A R G n f) (B : Finset α) (hc : B.card ≤ 4) (hr : Disjoint B R) :
    ∃ S, f S ∧ S.card ≤ n ∧ Disjoint S B ∧ Disjoint S G := by
  let C := (B ∩ A) \ G
  have cb : C ⊆ B := fun _ h' => (mem_inter.mp (mem_sdiff.mp h').1).1
  have ca : C ⊆ A := fun _ h' => (mem_inter.mp (mem_sdiff.mp h').1).2
  have cg : Disjoint C G := disjoint_left.mpr fun _ h' => (mem_sdiff.mp h').2
  obtain ⟨S,good,sa,bound,d,e⟩ := h C ca ((card_le_card cb).trans hc) (hr.mono_left cb) cg
  refine ⟨S,good,bound,disjoint_left.mpr ?_,e⟩
  intro i hi hb
  have ni : i ∉ G := disjoint_left.mp e hi
  exact disjoint_left.mp d hi (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hb,sa hi⟩,ni⟩)

private theorem single {A R G : Finset α} {f : Finset α → Prop}
    (h : Offers A R G 1 f) (B C : Finset α)
    (bc : (B \ G).card ≤ 1) (cc : C.card ≤ 3)
    (br : Disjoint B R) (cr : Disjoint C R) :
    ∃ S, f S ∧ S.card ≤ 1 ∧ Disjoint S B ∧ Disjoint S C := by
  have hc : (B \ G ∪ C).card ≤ 4 :=
    (card_union_le _ _).trans (Nat.add_le_add bc cc)
  have hr : Disjoint (B \ G ∪ C) R :=
    disjoint_union_left.mpr ⟨br.mono_left sdiff_subset,cr⟩
  obtain ⟨S,good,bound,d,e⟩ := select h _ hc hr
  obtain ⟨db,dc⟩ := disjoint_union_right.mp d
  refine ⟨S,good,bound,disjoint_left.mpr ?_,dc⟩
  intro i hi hb
  have ni : i ∉ G := disjoint_left.mp e hi
  exact disjoint_left.mp db hi (mem_sdiff.mpr ⟨hb,ni⟩)

theorem choose_four {A R T U V G H : Finset α} {f g h k : Finset α → Prop}
    (hf : Offers A R ∅ 2 f) (hg : Offers A T G 1 g)
    (hh : Offers A U ∅ 2 h) (hk : Offers A V H 1 k)
    (cr : R.card ≤ 2) (cu : U.card ≤ 2) (cv : V.card ≤ 1)
    (rg : (R \ G).card ≤ 1) (uh : (U \ H).card ≤ 1)
    (rt : Disjoint R T) (uv : Disjoint U V) (cross : Disjoint (R ∪ T) (U ∪ V)) :
    ∃ a b c d, f a ∧ g b ∧ h c ∧ k d ∧ Disjoint a b ∧ Disjoint c d ∧
      Disjoint (a ∪ b) (c ∪ d) := by
  obtain ⟨ro,to'⟩ := disjoint_union_left.mp cross
  obtain ⟨ru,rv⟩ := disjoint_union_right.mp ro
  obtain ⟨b,gb,cb,br,bo⟩ := single hg R (U ∪ V) rg
    ((card_union_le _ _).trans (Nat.add_le_add cu cv)) rt to'.symm
  obtain ⟨bu,bv⟩ := disjoint_union_right.mp bo
  obtain ⟨d,kd,cd,du,do'⟩ := single hk U (R ∪ b) uh
    ((card_union_le _ _).trans (Nat.add_le_add cr cb)) uv
    (disjoint_union_left.mpr ⟨rv,bv⟩)
  obtain ⟨dr,db⟩ := disjoint_union_right.mp do'
  have cbs : (b ∪ d).card ≤ 2 := (card_union_le _ _).trans (Nat.add_le_add cb cd)
  have bs : Disjoint (b ∪ d) R := disjoint_union_left.mpr ⟨br,dr⟩
  obtain ⟨a,fa,ca,ao,_⟩ := select hf ((b ∪ d) ∪ U)
    ((card_union_le _ _).trans (Nat.add_le_add cbs cu))
    (disjoint_union_left.mpr ⟨bs,ru.symm⟩)
  obtain ⟨ab',au⟩ := disjoint_union_right.mp ao
  obtain ⟨ab,ad⟩ := disjoint_union_right.mp ab'
  have bs' : Disjoint (b ∪ d) U := disjoint_union_left.mpr ⟨bu,du⟩
  obtain ⟨c,hc,_,co,_⟩ := select hh ((b ∪ d) ∪ a)
    ((card_union_le _ _).trans (Nat.add_le_add cbs ca))
    (disjoint_union_left.mpr ⟨bs',au⟩)
  obtain ⟨cb',ca'⟩ := disjoint_union_right.mp co
  obtain ⟨cb'',cd'⟩ := disjoint_union_right.mp cb'
  exact ⟨a,b,c,d,fa,gb,hc,kd,ab,cd',disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨ca'.symm,ad⟩,disjoint_union_right.mpr ⟨cb''.symm,db.symm⟩⟩⟩

end V6.Slot
