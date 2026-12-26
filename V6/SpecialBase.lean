import V6.RetainBase

/-! A failed special conversion yields at least n-6 distinct labels
with the same recorded terminal. -/
namespace V6.Row.Retain
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P B : Color V D} {x y z w t : V}
  {F I O C H K : Finset (Fin D)} {a e g d : Fin D} {n : ℕ}

omit [Fintype V] in
theorem special_outside (wt : P.edge w t g) (kg : g ∈ K)
    (md : P.miss t d) (fd : d ∉ H) (he : e ∈ H)
    (bad : ¬ Flexible P x w t H K g d 4) :
    d ∈ P.outside x e := by
  refine mem_filter.mpr ⟨mem_univ _,?_,fun eq => fd (eq.symm ▸ he)⟩
  intro mx
  have ix := mem_missing.mpr mx
  have dg : d ≠ g := by rintro rfl; exact md ⟨_,P.symm wt⟩
  apply bad
  intro C _ _ _ nc
  refine ⟨d,{d},⟨wt,⟨md,fd,ix,fd,fun _ => rfl,?_⟩,dg,.inl ⟨kg,rfl⟩⟩,by simp [nc]⟩
  simpa [convert,ix] using md

theorem special_records (st : Stage P B x (P.missing x) F I O 2 3)
    (hn : n ≤ (P.missing x \ insert e (insert a F)).card)
    (tx : t ≠ x) (wt : P.edge w t g) (sp : g ∈ ({a,e} : Finset (Fin D)))
    (md : P.miss t d) (fd : d ∉ shield F I O a e)
    (bad : ¬ Flexible P x w t (shield F I O a e) (insert e (insert a I)) g d 4) :
    d ∈ P.outside x e ∧
      n - 6 ≤ ((P.missing x).filter fun i => P.record x i d = some t).card := by
  have kg : g ∈ insert e (insert a I) := by
    simp only [mem_insert,mem_singleton] at sp
    rcases sp with rfl|rfl <;> simp
  have out := special_outside wt kg md fd (by simp [shield]) bad (e := e)
  have nd := (mem_filter.mp out).2.1
  have dx : d ∉ P.missing x := fun m => nd (mem_missing.mp m)
  refine ⟨out,?_⟩
  unfold Flexible at bad
  push_neg at bad
  obtain ⟨C,_,cap,_,_,no⟩ := bad
  let A := P.missing x \ insert e (insert a F)
  have sz : (I ∪ C).card ≤ 6 := (card_union_le _ _).trans (Nat.add_le_add st.ic cap)
  have b : n - 6 ≤ (A \ (I ∪ C)).card :=
    (show n - 6 ≤ A.card - (I ∪ C).card from (Nat.sub_le_sub_right hn _).trans (Nat.sub_le_sub_left sz _)).trans (le_card_sdiff _ _)
  refine b.trans (card_le_card ?_)
  intro i hi
  obtain ⟨inA,avoid⟩ := mem_sdiff.mp hi
  obtain ⟨ix,fresh⟩ := mem_sdiff.mp inA
  have fo : i ∉ O := fun m => disjoint_left.mp st.outside m ix
  simp only [mem_insert,mem_union,not_or] at avoid fresh
  have fi : i ∉ shield F I O a e := by
    simp only [shield,mem_insert,mem_union,not_or]
    exact ⟨fresh.1,fresh.2.1,fresh.2.2,avoid.1,fo⟩
  have ig : i ≠ g := by
    rintro rfl
    simp only [mem_insert,mem_singleton] at sp
    exact sp.elim fresh.2.1 fresh.1
  refine mem_filter.mpr ⟨ix,record_of (mem_missing.mp ix) nd tx ?_ md⟩
  apply Classical.byContradiction
  intro nl
  have ok : (convert P x d i).miss t i := by
    rw [convert,if_neg dx]
    exact (off_path nl).2.mpr md
  have test : Test P x w t (shield F I O a e) (insert e (insert a I)) g d i {i} :=
    ⟨wt,⟨md,fd,ix,fi,fun q => (dx q).elim,ok⟩,ig,.inl ⟨kg,rfl⟩⟩
  exact no i {i} test (by simp [avoid.2])

end
end V6.Row.Retain
