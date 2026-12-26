import V6.DExceptPick

/-! Each of the six possible orders of discovery determines the three
test labels. The two outside labels are ordered. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D}
  {x y v : V} {a e c d g i : Fin D}

private def six (I O : Finset (Fin D) → Fin D) : Finset (Fin D × Fin D × Fin D) :=
  let u := O ∅
  let w := I ∅
  let r := O {w}
  let s := O {w,r}
  let m := O {u}
  let n := I {u,m}
  let b := I {u}
  let k := O {u,b}
  {(u,m,n),(m,u,n),(u,k,b),(k,u,b),(r,s,w),(s,r,w)}

private theorem six_card (I O : Finset (Fin D) → Fin D) : (six I O).card ≤ 6 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))))))

private theorem discover (I O : Finset (Fin D) → Fin D)
    (test : ∀ F ⊆ ({g,d,i} : Finset (Fin D)), F.card ≤ 2 →
      (g ∉ F ∧ g = O F) ∨ (d ∉ F ∧ d = O F) ∨ (i ∉ F ∧ i = I F)) :
    (g,d,i) ∈ six I O := by
  have third (u w : Fin D) (su : u ∈ ({g,d,i} : Finset _)) (sw : w ∈ ({g,d,i} : Finset _)) :=
    test {u,w} (insert_subset su (singleton_subset_iff.mpr sw)) card_le_two
  have next_hit (u : Fin D) (su : u ∈ ({g,d,i} : Finset _)) :=
    test {u} (singleton_subset_iff.mpr su) (by simp)
  rcases test ∅ (empty_subset _) (by simp) with ⟨_,hg⟩|⟨_,hd⟩|⟨_,hi⟩
  · rcases next_hit g (by simp) with ⟨n,_⟩|⟨_,hd⟩|⟨_,hi⟩
    · exact (n (by simp)).elim
    · have hi : i = I {g,d} := by
        rcases third g d (by simp) (by simp) with ⟨n,_⟩|⟨n,_⟩|⟨_,b⟩
        · exact (n (by simp)).elim
        · exact (n (by simp)).elim
        exact b
      simp only [six,mem_insert,mem_singleton]
      exact Or.inl (by rw [hi,hd,hg])
    · have hd : d = O {g,i} := by
        rcases third g i (by simp) (by simp) with ⟨n,_⟩|⟨_,b⟩|⟨n,_⟩
        · exact (n (by simp)).elim
        · exact b
        exact (n (by simp)).elim
      simp only [six,mem_insert,mem_singleton]
      exact Or.inr (Or.inr (Or.inl (by rw [hd,hi,hg])))
  · rcases next_hit d (by simp) with ⟨_,hg⟩|⟨n,_⟩|⟨_,hi⟩
    · have hi : i = I {d,g} := by
        rcases third d g (by simp) (by simp) with ⟨n,_⟩|⟨n,_⟩|⟨_,b⟩
        · exact (n (by simp)).elim
        · exact (n (by simp)).elim
        exact b
      simp only [six,mem_insert,mem_singleton]
      exact Or.inr (Or.inl (by rw [hi,hg,hd]))
    · exact (n (by simp)).elim
    · have hg : g = O {d,i} := by
        rcases third d i (by simp) (by simp) with ⟨_,b⟩|⟨n,_⟩|⟨n,_⟩
        · exact b
        · exact (n (by simp)).elim
        exact (n (by simp)).elim
      simp only [six,mem_insert,mem_singleton]
      exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hg,hi,hd]))))
  · rcases next_hit i (by simp) with ⟨_,hg⟩|⟨_,hd⟩|⟨n,_⟩
    · have hd : d = O {i,g} := by
        rcases third i g (by simp) (by simp) with ⟨n,_⟩|⟨_,b⟩|⟨n,_⟩
        · exact (n (by simp)).elim
        · exact b
        exact (n (by simp)).elim
      simp only [six,mem_insert,mem_singleton]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hd,hg,hi])))))
    · have hg : g = O {i,d} := by
        rcases third i d (by simp) (by simp) with ⟨_,b⟩|⟨n,_⟩|⟨n,_⟩
        · exact b
        · exact (n (by simp)).elim
        exact (n (by simp)).elim
      simp only [six,mem_insert,mem_singleton]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hg,hd,hi])))))
    · exact (n (by simp)).elim

theorem short_except3 (h : P.Blank x y) (he : P.miss y e)
    (_hk : 4 ≤ (P.missing x).card) (hv : v ∈ shortV P x y e) :
    (except3 P x y v e).card ≤ 6 := by
  obtain ⟨a,ev,m⟩ := short_rule h he hv
  obtain ⟨I,O,hit⟩ := hits_rule ev m
  refine le_trans (card_le_card ?_) (six_card I O)
  rintro ⟨g,d,i⟩ hi
  obtain ⟨el,gg,dd,ii,bad⟩ := (mem_filter.mp hi).2
  change i ∈ P.missing x at ii
  have ig : g ∉ P.missing x := fun e => (mem_filter.mp gg).2.1 (mem_missing.mp e)
  have id' : d ∉ P.missing x := fun e => (mem_filter.mp dd).2.1 (mem_missing.mp e)
  have ai : a ≠ i := by rintro rfl; exact mem_missing.mp ii ⟨v,ev⟩
  have ei : e ≠ i := by rintro rfl; exact h.block.disj h.ne h.empty (mem_missing.mp ii) he
  obtain ⟨na,ne⟩ := el.avoid ev
  let S : Finset (Fin D) := {g,d,i}
  have sa : a ∉ S := by
    simp only [mem_insert,mem_singleton,not_or] at na
    simp [S,na.1,na.2,ai]
  have se : e ∉ S := by
    simp only [mem_insert,mem_singleton,not_or] at ne
    simp [S,ne.1,ne.2,ei]
  apply discover
  intro F sub sz
  have one : F ∩ P.missing x ⊆ ({i} : Finset _) := by
    intro k hk
    obtain ⟨kf,km⟩ := mem_inter.mp hk
    rcases mem_insert.mp (sub kf) with rfl|f
    · contradiction
    rcases mem_insert.mp f with rfl|f
    · contradiction
    exact f
  obtain ⟨k,ks,n,b,c⟩ := hit S sa se bad F sub sz ((card_le_card one).trans (by simp))
  simp only [S,mem_insert,mem_singleton] at ks
  rcases ks with rfl|rfl|rfl
  · exact .inl ⟨n,c ig⟩
  · exact .inr (.inl ⟨n,c id'⟩)
  · exact .inr (.inr ⟨n,b ii⟩)

end
end V6.DCount
