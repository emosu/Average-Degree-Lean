import V6.FreeGapBase

/-! Missing colors outside the witness have at least k-2 common endpoints.
At a mark the stronger bound k-1 holds. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y z t v : V}
    {a c e : Fin D} {F : Finset (Fin D)} {S : Finset V} {W : V → Finset (Fin D)}

omit [Fintype V] in
theorem free_uniform (h : P.Blank x y) (he : P.miss y e) (hz : P.edge y z a)
    (hv : P.edge x v a) (na : a ∉ F) (ne : e ∉ F) (fr : P.Free x z a e F) :
    Row.UniformMove P x y a e F := by
  obtain ⟨K,df,ck,_,Q,aug,bl,keep⟩ := free_move h hz hv he na ne fr
  let L := insert a (insert e K)
  have cl : L.card ≤ 6 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by omega)))
  refine ⟨v,hv,L,by simp [L],by simp [L],by simp [L,na,ne,df],
    (card_le_card inter_subset_left).trans (cl.trans (by decide)),
    (card_le_card sdiff_subset).trans (cl.trans (by decide)),Q,aug,bl,?_⟩
  intro u w i hi
  exact keep u w i (mem_compl.mpr fun h => mem_compl.mp hi (mem_insert_of_mem
    (mem_insert_of_mem h)))

omit [Fintype V] in
theorem FailsAt.locked (h : P.Blank x y) (he : P.miss y e) (hf : FailsAt P x y e z F) :
    ∃ a, P.edge y z a ∧ a ∉ F ∧ e ∉ F ∧ ¬ P.Free x z a e F := by
  obtain ⟨a,ea,⟨ma,rfl⟩|⟨⟨v,hv⟩,na,ne,_,no⟩,_⟩ := hf
  · exact ⟨a,ea,by simp,by simp,mark_locked h ea ma he⟩
  · exact ⟨a,ea,na,ne,fun fr => no (free_uniform h he ea hv na ne fr)⟩

theorem FailsAt.sees (h : P.Blank x y) (he : P.miss y e) (hf : FailsAt P x y e z F) :
    P.sees z e := by
  obtain ⟨_,ea,_,ne,fr⟩ := hf.locked h he
  exact (failure h ea he ne (.inr fr)).1

theorem mark_N (h : P.Blank x y) (he : P.miss y e) (hz : z ∈ P.marks x y)
    (hc : c ∈ P.missing z) :
    c ∈ P.outside x e ∧ (P.missing x).card - 1 ≤ N P x c z := by
  obtain ⟨a,ma,ea⟩ := (mem_filter.mp hz).2
  obtain ⟨out,rec⟩ := (failure h ea he (not_mem_empty _) (.inl ma)).2 c
    (mem_missing.mp hc) (not_mem_empty _)
  have sub : (P.missing x).erase a ⊆ (P.missing x).filter fun i => P.record x i c = some z := by
    intro i hi
    obtain ⟨ne,mi⟩ := mem_erase.mp hi
    exact mem_filter.mpr ⟨mi,rec i (mem_missing.mp mi) (not_mem_empty _) ne⟩
  exact ⟨out,by simpa only [card_erase_of_mem (mem_missing.mpr ma),N] using card_le_card sub⟩

theorem mark_strongAt (h : P.Blank x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) (hz : z ∈ P.marks x y) :
    strongAt P x z e = P.missing z := by
  refine Subset.antisymm (strongAt_miss hk) ?_
  intro c hc
  obtain ⟨out,b⟩ := mark_N h he hz hc
  exact mem_filter.mpr ⟨out,(Nat.sub_le_sub_left (by decide : 1 ≤ 2) _).trans b⟩

theorem strong_marks (h : P.Blank x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) :
    (strong P x e (P.marks x y)).card = ∑ z ∈ P.marks x y, (P.missing z).card := by
  rw [strong_card hk]
  exact sum_congr rfl fun _ hz => congrArg Finset.card (mark_strongAt h he hk hz)

theorem FailsAt.contains (h : P.Blank x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) (hf : FailsAt P x y e z F) :
    P.missing z \ strongAt P x z e ⊆ F := by
  intro c hc
  obtain ⟨mc,n⟩ := mem_sdiff.mp hc
  by_cases mz : z ∈ P.marks x y
  · exact (n ((mark_strongAt h he hk mz).symm ▸ mc)).elim
  by_contra nc
  obtain ⟨a,ea,_,ne,no⟩ := hf.locked h he
  obtain ⟨out,rec⟩ := (failure h ea he ne (.inr no)).2 c (mem_missing.mp mc) nc
  have sub : P.missing x \ F ⊆ (P.missing x).filter fun i => P.record x i c = some z := by
    intro i hi
    obtain ⟨ix,ni⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨ix,rec i (mem_missing.mp ix) ni (by
      rintro rfl
      exact mz (mem_filter.mpr ⟨mem_univ _,i,mem_missing.mp ix,ea⟩))⟩
  have b : (P.missing x \ F).card ≤ N P x c z := card_le_card sub
  have ck := (card_le_card (show P.missing x ∩ F ⊆ F from inter_subset_right)).trans hf.card
  have := card_sdiff_add_card_inter (P.missing x) F
  exact n (mem_filter.mpr ⟨out,by omega⟩)

theorem FailsAt.freeAbs (h : P.Blank x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) (hf : FailsAt P x y e z F)
    (hc : c ∈ P.missing z \ strongAt P x z e) : FreeAbs P x z e c := by
  obtain ⟨mc,n⟩ := mem_sdiff.mp hc
  refine ⟨mem_missing.mp mc,or_iff_not_imp_left.mpr fun nmx => ?_⟩
  have ne : c ≠ e := by
    rintro rfl
    exact mem_missing.mp mc (hf.sees h he)
  have out : c ∈ P.outside x e := mem_filter.mpr ⟨mem_univ _,nmx,ne⟩
  have q : ¬ (P.missing x).card - 2 ≤ N P x c z :=
    fun b => n (mem_filter.mpr ⟨out,b⟩)
  exact ⟨out,by omega⟩

theorem FailsAt.one (h : P.Blank x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) (hf : FailsAt P x y e z F) :
    (P.missing z \ strongAt P x z e).card ≤ 1 := by
  by_cases mz : z ∈ P.marks x y
  · simp [mark_strongAt h he hk mz]
  refine card_le_one.mpr ?_
  intro c hc d hd
  have fc := hf.freeAbs h he hk hc
  have fd := hf.freeAbs h he hk hd
  obtain ⟨a,ea,_,no⟩ := hf
  by_contra ne
  exact no (fun ma => mz (mem_filter.mpr ⟨mem_univ _,a,ma,ea⟩)) ⟨c,d,ne,fc,fd⟩

end
end V6.DCount
