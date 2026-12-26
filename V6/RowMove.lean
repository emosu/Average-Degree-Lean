import V6.Opening

namespace V6.Row
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {K F : Finset (Fin D)} {L : Sites V}
  {P Q R B C : Color V D} {a b c d e : Fin D} {T U : Finset (Fin D)}

/-- Off-x interchanges with specified inside and outside color budgets. -/
structure Stage (P Q : Color V D) (x : V) (A F I O : Finset (Fin D)) (n m : ℕ) : Prop where
  off : Off P Q x (I ∪ O)
  inside : I ⊆ A
  outside : Disjoint O A
  avoidI : Disjoint I F
  avoidO : Disjoint O F
  ic : I.card ≤ n
  oc : O.card ≤ m

theorem Stage.join {x : V} {A I O I' O' : Finset (Fin D)} {m n m' n' : ℕ}
    (h : Stage P Q x A F I O n m) (g : Stage Q R x A F I' O' n' m') :
    Stage P R x A F (I ∪ I') (O ∪ O') (n+n') (m+m') := by
  have he : (I ∪ O) ∪ (I' ∪ O') = (I ∪ I') ∪ (O ∪ O') := by
    ext a; simp only [mem_union]; tauto
  refine ⟨he ▸ h.off.join g.off,union_subset h.inside g.inside,
    disjoint_union_left.mpr ⟨h.outside,g.outside⟩,
    disjoint_union_left.mpr ⟨h.avoidI,g.avoidI⟩,disjoint_union_left.mpr ⟨h.avoidO,g.avoidO⟩,
    (card_union_le _ _).trans (Nat.add_le_add h.ic g.ic),
    (card_union_le _ _).trans (Nat.add_le_add h.oc g.oc)⟩

def Limited (P : Color V D) (x y v : V) (F : Finset (Fin D)) : Prop :=
  ∃ I O : Finset (Fin D), I ⊆ P.missing x ∧ Disjoint O (P.missing x) ∧
    Disjoint I F ∧ Disjoint O F ∧ I.card ≤ 8 ∧ O.card ≤ 11 ∧
    P.Moves x y v (I ∪ O)ᶜ

/-- Lemma 3.2(ii). The opening and the two subsequent preparations
can be any off-x recolorings within the three respective budgets. -/
theorem row_move {I₀ I₁ I₂ O₀ O₁ O₂ : Finset (Fin D)}
    (blank : P.Blank L.x L.y) (ha : a ∉ F) (he : e ∉ F) (my : P.miss L.y e)
    (opening : Stage P B L.x (P.missing L.x) F I₀ O₀ 2 3)
    (first : Stage B C L.x (P.missing L.x) F I₁ O₁ 3 3)
    (second : Stage C Q L.x (P.missing L.x) F I₂ O₂ 3 3)
    (r : Ready (insert e (insert a (I₀ ∪ I₁ ∪ I₂))) Q L a b c d e T U) :
    ¬ P.miss L.x a ∧ ∃ v, P.edge L.x v a ∧ Limited P L.x L.y v F := by
  let I := I₀ ∪ I₁ ∪ I₂
  let O := O₀ ∪ O₁ ∪ O₂
  let K := insert e (insert a I)
  have st : Stage P Q L.x (P.missing L.x) F I O 8 9 := (opening.join first).join second
  have hq : Blank Q L.x L.y := blank.transfer st.off.adj
  have same (i) : Q.miss L.x i ↔ P.miss L.x i :=
    not_congr (exists_congr (fun v => st.off.star v i))
  have hA : ¬ P.miss L.x a := by
    intro ma
    have only (i) (hi : i ∈ K) (ne : i ≠ e) : Q.miss L.x i := by
      apply (same i).mpr
      rcases mem_insert.mp ((mem_insert.mp hi).resolve_left ne) with rfl|h
      · exact ma
      · exact mem_missing.mp (st.inside h)
    obtain ⟨R,hr,_⟩ := r.complete only
    exact hq.block R hr
  have ee : e ∉ P.missing L.x :=
    fun m => blank.block.disj blank.ne blank.empty (mem_missing.mp m) my
  obtain ⟨v,hv⟩ := (show P.sees L.x a from not_not.mp hA)
  have qv := (st.off.star v a).mpr hv
  have only (i) (hi : i ∈ K) (ne : i ≠ e) : (Q.cut L.x v).miss L.x i := by
    rcases mem_insert.mp ((mem_insert.mp hi).resolve_left ne) with rfl|h
    · exact cut_miss qv
    · exact cut_spare ((same _).mpr (mem_missing.mp (st.inside h)))
  obtain ⟨R,hr,hk⟩ := (r.erase v).complete only
  let J := insert e (insert a O)
  have ao : a ∉ P.missing L.x := fun m => hA (mem_missing.mp m)
  have ja : Disjoint J (P.missing L.x) := disjoint_insert_left.mpr
    ⟨ee,disjoint_insert_left.mpr ⟨ao,st.outside⟩⟩
  have jf : Disjoint J F := disjoint_insert_left.mpr
    ⟨he,disjoint_insert_left.mpr ⟨ha,st.avoidO⟩⟩
  have jc : J.card ≤ 11 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ st.oc)))
  refine ⟨hA,v,hv,I,J,st.inside,ja,st.avoidI,jf,st.ic,jc,R,?_,?_,?_⟩
  · intro u w
    rw [aug, hr, aug, cut_adj, st.off.adj, aug]
    by_cases hw : u = L.x ∧ w = v ∨ w = L.x ∧ u = v
    · have h : P.adj u w := by
        rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨_,hv⟩
        · exact ⟨_,P.symm hv⟩
      exact iff_of_true (Or.inr hw) (Or.inl h)
    · simp [hw]
  · have vy : v ≠ L.y := by rintro rfl; exact blank.empty ⟨_,hv⟩
    rw [hr,aug,cut_adj]
    rintro (⟨_,n⟩|⟨_,h⟩|⟨_,h⟩)
    · exact n (.inl ⟨rfl,rfl⟩)
    · exact vy h
    · exact blank.ne h
  · intro u w i hi
    simp only [mem_compl,mem_union,J,mem_insert,not_or] at hi
    obtain ⟨ni,ne,na,no⟩ := hi
    have nk : i ∉ K := by simp [K,ni,ne,na]
    rw [hk u w i nk]
    have eq := st.off.keep u w i (by simp [ni,no])
    refine ⟨fun f => ⟨eq.mpr f,?_⟩,fun f => eq.mp f.1⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact na (P.uniq f hv)
    · exact na (P.uniq (P.symm f) hv)

end
end V6.Row
