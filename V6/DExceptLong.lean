import V6.DDest

/-! Exceptional pairs at the direct, successful and added destinations. -/
namespace V6.DCount
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
    {x y z v t : V} {a e i m c d g : Fin D} {j : ℕ} {H K F : Finset (Fin D)}

omit [Fintype V] in
theorem direct (h : P.Blank x y) (hv : P.edge x v a) (ma : P.miss y a) :
    P.Moves x y v ({a} : Finset (Fin D))ᶜ := by
  have na : ¬ (P.cut x v).adj x y := fun u => h.empty (cut_adj.mp u).1
  let Q := fill h.ne na (cut_miss hv) (Row.cut_preserve ma)
  have eq (u w) : Q.adj u w ↔ (P.cut x v).aug x y u w := fill_adj _ _ _ _
  refine ⟨Q,?_,?_,?_⟩
  · intro u w
    rw [aug,eq,aug,cut_adj,aug]
    by_cases hw : u = x ∧ w = v ∨ w = x ∧ u = v
    · have ew : P.adj u w := by
        rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨_,hv⟩
        · exact ⟨_,P.symm hv⟩
      exact iff_of_true (.inr hw) (.inl ew)
    simp [hw]
  · rw [eq,aug,cut_adj]
    rintro (⟨_,n⟩|⟨_,h'⟩|⟨_,h'⟩)
    · exact n (.inl ⟨rfl,rfl⟩)
    · exact h.empty ⟨a,h' ▸ hv⟩
    · exact h.ne h'
  · intro u w i hi
    have n : i ≠ a := fun eq => mem_compl.mp hi (mem_singleton.mpr eq)
    constructor
    · intro q
      refine Or.inl ⟨q,?_⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact n (P.uniq q hv)
      · exact n (P.uniq (P.symm q) hv)
    · rintro (⟨e,_⟩|⟨_,eq⟩)
      · exact e
      · exact (n eq).elim

omit [Fintype V] in
theorem direct_can (h : P.Blank x y) (hv : P.edge x v a) (ma : P.miss y a)
    (na : a ∉ F) (j : ℕ) : Can P x y v j F := by
  have out : a ∉ P.missing x := fun g => mem_missing.mp g ⟨v,hv⟩
  exact ⟨⟨_,hv⟩,{a},by simp [na],by simp [out],direct h hv ma⟩

theorem usable (h : P.Blank x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) (hv : P.edge x v a) (hz : P.edge y z a)
    (na : a ∉ F) (ne : e ∉ F) (hs : F.card ≤ 2)
    (hc : FreeAbs P x z e c) (nc : c ∉ F) : Can P x y v 8 F := by
  have az : a ∉ P.missing x := fun g => mem_missing.mp g ⟨v,hv⟩
  have fr : P.Free x z a e F := by
    by_contra no
    obtain ⟨o,ap⟩ := (failure h hz he ne (.inr no)).2 c hc.1 nc
    rcases hc.2 with m|⟨_,small⟩
    · exact (mem_filter.mp o).2.1 m
    have sub : P.missing x \ F ⊆ ((P.missing x).filter fun i => P.record x i c = some z) := by
      intro i hi
      obtain ⟨ix,ni⟩ := mem_sdiff.mp hi
      exact mem_filter.mpr ⟨ix,ap i (mem_missing.mp ix) ni (by rintro rfl; contradiction)⟩
    have b := (card_le_card sub).trans small
    have ck := card_le_card (show P.missing x ∩ F ⊆ F from inter_subset_right)
    have := card_sdiff_add_card_inter (P.missing x) F
    omega
  obtain ⟨K,dj,_,k,mv⟩ := free_move h hz hv he na ne fr
  exact ⟨⟨_,hv⟩,K,dj,k.trans (by decide),mv⟩

omit [Fintype V] in
theorem Eligible.avoid (el : Eligible P x v e g d) (hv : P.edge x v a) :
    a ∉ ({g,d} : Finset (Fin D)) ∧ e ∉ ({g,d} : Finset (Fin D)) := by
  obtain ⟨_,ng,nd,eg,ed⟩ := el
  constructor
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> contradiction
  · simp [ng.symm,nd.symm]

omit [Fintype V] in
theorem pair_small {u w : Fin D} (ne : u ≠ w) (hu : u ∈ ({g,d} : Finset _))
    (hw : w ∈ ({g,d} : Finset _)) :
    (g,d) ∈ ({(u,w),(w,u)} : Finset (Fin D × Fin D)) := by
  simp only [mem_insert,mem_singleton] at hu hw ⊢
  rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;> simp_all

theorem long_except2 (h : P.Blank x y) (he : P.miss y e) (hk : 13 ≤ (P.missing x).card)
    (hv : v ∈ longV P x y e) : (except2 P x y v e 8).card ≤ 2 := by
  obtain ⟨a,ev,good⟩ := (mem_filter.mp hv).2
  rcases good with ma|s|⟨z,ez,c,d,ne,fc,fd⟩
  · suffices except2 P x y v e 8 = ∅ by simp [this]
    apply eq_empty_of_forall_not_mem
    rintro ⟨g,r⟩ hr
    obtain ⟨el,n⟩ := (mem_filter.mp hr).2
    exact n (direct_can h ev ma (el.avoid ev).1 _)
  · suffices except2 P x y v e 8 = ∅ by simp [this]
    apply eq_empty_of_forall_not_mem
    rintro ⟨g,r⟩ hr
    obtain ⟨el,n⟩ := (mem_filter.mp hr).2
    obtain ⟨na,nη⟩ := el.avoid ev
    obtain ⟨w,ew,K,_,_,dj,ki,_,mv⟩ := s _ na nη card_le_two
    rw [P.det ew ev] at mv
    exact n ⟨⟨_,ev⟩,K,dj,ki,mv⟩
  · refine le_trans (card_le_card ?_) (card_le_two (a := (c,d)) (b := (d,c)))
    rintro ⟨g,r⟩ hr
    obtain ⟨el,n⟩ := (mem_filter.mp hr).2
    obtain ⟨na,nη⟩ := el.avoid ev
    exact pair_small ne (Classical.byContradiction fun nc => n (usable h he hk ev ez na nη card_le_two fc nc))
      (Classical.byContradiction fun nd => n (usable h he hk ev ez na nη card_le_two fd nd))

end
end V6.DCount
