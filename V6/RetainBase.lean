import V6.RetainLabels

/-! Section 5. The original edges of a row and their admissible openings. -/
namespace V6.Row.Retain
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P B : Color V D} {x y z w t u : V}
  {F I O Q : Finset (Fin D)} {a e β g h : Fin D}

structure Base (P : Color V D) (x y z w : V) (a e β : Fin D) (F : Finset (Fin D)) : Prop where
  blank : P.Blank x y
  xz : x ≠ z
  xw : x ≠ w
  yw : y ≠ w
  yz : P.edge y z a
  zw : P.edge z w β
  my : P.miss y e
  witness : UniformWitness P x y a e F
  free : β ∉ F

theorem Base.forbid (r : Base P x y z w a e β F) : a ∉ F ∧ e ∉ F ∧ F.card ≤ 2 := by
  rcases r.witness with ⟨_,rfl⟩|⟨_,af,ef,cf,_⟩
  · simp
  · exact ⟨af,ef,cf⟩

theorem Base.ba (r : Base P x y z w a e β F) : β ≠ a := by
  rintro rfl
  exact r.yw (P.det (P.symm r.yz) r.zw)

/-- The opening invariants before the choice of any padding. -/
structure Admit (P B : Color V D) (x y z w : V) (a e : Fin D) (F I O : Finset (Fin D)) : Prop where
  stage : Stage P B x (P.missing x) F I O 2 3
  af : a ∉ I ∪ O
  ef : e ∉ I ∪ O
  ma : B.edge y z a
  me : B.miss y e
  last : ∃ b ∈ insert e I, B.edge z w b

theorem Base.admit (r : Base P x y z w a e β F)
    (st : Stage P B x (P.missing x) F I O 2 3)
    (af : a ∉ I ∪ O) (ef : e ∉ I ∪ O) (last : ∃ b ∈ insert e I, B.edge z w b) :
    Admit P B x y z w a e F I O :=
  ⟨st,af,ef,(st.off.keep _ _ _ af).mpr r.yz,(st.off.miss ef).mpr r.my,last⟩

def Ready (P : Color V D) (x : V) (e β : Fin D) := β ∈ insert e (P.missing x)
def initial (e β : Fin D) : Finset (Fin D) := if β = e then ∅ else {β}

def Padded (P B : Color V D) (x : V) (e β : Fin D) (I O : Finset (Fin D)) : Prop :=
  if Ready P x e β then B = P ∧ I = initial e β ∧ O = ∅ else I.card = 2

theorem Base.ready_admit (r : Base P x y z w a e β F) (rd : Ready P x e β) :
    Admit P P x y z w a e F (initial e β) ∅ := by
  by_cases be : β = e
  · rw [initial, if_pos be]
    exact r.admit ⟨Off.identity _ _ _,empty_subset _,by simp,by simp,by simp,by simp,by simp⟩
      (by simp) (by simp) ⟨β,by simp [be],r.zw⟩
  · rw [initial,if_neg be]
    have ib := (mem_insert.mp rd).resolve_left be
    exact r.admit ⟨Off.identity _ _ _,singleton_subset_iff.mpr ib,by simp,by simp [r.free],
      by simp,by simp,by simp⟩ (by simp [Ne.symm r.ba]) (by simp [Ne.symm be])
      ⟨β,by simp,r.zw⟩

/-- Padding preserves the original opening and leaves all nominated edges untouched. -/
theorem Admit.pad (ad : Admit P B x y z w a e F I O) (r : Base P x y z w a e β F)
    (hk : 13 ≤ (P.missing x).card) (nr : ¬ Ready P x e β) (qs : Q.card ≤ 2)
    (dis : Disjoint Q (I ∪ O)) :
    ∃ J, I ⊆ J ∧ Admit P B x y z w a e F J O ∧ Padded P B x e β J O ∧ Disjoint Q (J ∪ O) := by
  let T := insert e (insert a (F ∪ Q))
  have small : T.card ≤ 6 := (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_union_le _ _).trans
      (Nat.add_le_add r.forbid.2.2 qs)))))
  have sub : I ⊆ P.missing x \ T := by
    intro i hi
    refine mem_sdiff.mpr ⟨ad.stage.inside hi,?_⟩
    simp only [T,mem_insert,mem_union,not_or]
    exact ⟨fun p => ad.ef (p ▸ mem_union_left O hi),
      fun p => ad.af (p ▸ mem_union_left O hi),disjoint_left.mp ad.stage.avoidI hi,
      fun q => disjoint_left.mp dis q (mem_union_left O hi)⟩
  have many : 2 ≤ (P.missing x \ T).card := (show 2 ≤ (P.missing x).card - T.card by
    omega).trans (le_card_sdiff _ _)
  obtain ⟨J,ij,js,sz⟩ := exists_subsuperset_card_eq sub ad.stage.ic many
  have jt : Disjoint J T := disjoint_left.mpr fun _ j => (mem_sdiff.mp (js j)).2
  simp only [T,disjoint_insert_right,disjoint_union_right] at jt
  have off := ad.stage.off.expand (union_subset_union ij (Subset.refl O))
  obtain ⟨b,bk,be⟩ := ad.last
  have adm : Admit P B x y z w a e F J O := by
    refine r.admit ⟨off,js.trans sdiff_subset,ad.stage.outside,jt.2.2.1,
      ad.stage.avoidO,sz.le,ad.stage.oc⟩ ?_ ?_ ⟨b,?_,be⟩
    · exact fun m => (mem_union.mp m).elim jt.2.1 (fun o => ad.af (mem_union_right I o))
    · exact fun m => (mem_union.mp m).elim jt.1 (fun o => ad.ef (mem_union_right I o))
    · exact mem_insert.mpr ((mem_insert.mp bk).imp_right fun hi => ij hi)
  exact ⟨J,ij,adm,by simp [Padded,nr,sz],
    disjoint_union_right.mpr ⟨jt.2.2.2.symm,(disjoint_union_right.mp dis).2⟩⟩

end
end V6.Row.Retain