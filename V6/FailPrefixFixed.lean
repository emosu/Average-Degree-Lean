import V6.FailPrefix
namespace V6.Persist
open Color Row Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
  {x y z v u t : V} {e a i c ξ : Fin D} {j l : ℕ} {fixed : Bool}
  {A I H O W F : Finset (Fin D)}

open FailWalk

theorem fixed_exception (ha : A = P.missing x) (sub : I ⊆ A) (hi : i ∈ I)
    (fw : P.witness x y z a e true A I (j+1) W)
    (edge : P.edge y z a) (outside : a ∉ A)
    (st : Stage P Q x A ((A \ I) ∪ W) H O 1 2)
    (avoid : a ∉ H ∪ O) (single : H ⊆ {i})
    (lost : z ∉ Q.failures x y e true A I j) :
    ∃ c ∈ W, c ∈ penultimate Q x A I ∧ Q.miss z c ∧ first Q x z I c = I.erase i := by
  have ed := (st.off.keep _ _ _ avoid).mpr edge
  have no : ¬ ∀ c ∈ W, Q.required x z a e true A I c := by
    intro req
    exact lost (mem_filter.mpr ⟨mem_univ _,a,ed,persists fw st req,.inr outside⟩)
  push_neg at no
  obtain ⟨c,hc,req⟩ := no
  have free : c ∉ H ∪ O := by
    intro h
    rcases mem_union.mp h with f|f
    · exact disjoint_left.mp st.avoidI f (mem_union_right _ hc)
    · exact disjoint_left.mp st.avoidO f (mem_union_right _ hc)
  have old : P.required x z a e true A I c := by
    rcases fw with ⟨_,rfl⟩|⟨_,ξ,rfl,r,_⟩
    · simp at hc
    rw [mem_singleton] at hc
    exact hc.symm ▸ r
  have agr : Agree (H ∪ O)ᶜ P Q := fun r s b hn => (st.off.keep r s b (mem_compl.mp hn)).symm
  obtain ⟨co,m⟩ := old.2.2 rfl
  have miss : Q.miss z c := fun sees => req ⟨old.1,old.2.1,fun _ => ⟨co,.inl sees⟩⟩
  have all := (m.resolve_left ((agr.miss (mem_compl.mpr free)).mpr miss)).2
  have mx : ∀ d, P.miss x d ↔ Q.miss x d := fun d =>
    not_congr (exists_congr fun v => (st.off.star v d).symm)
  have good (d : Fin D) (h : d ∈ I.erase i) : Q.record x d c = some z := by
    obtain ⟨ne,dI⟩ := mem_erase.mp h
    have da := sub dI
    have out : d ∉ H ∪ O := by
      intro h
      exact (mem_union.mp h).elim (fun m => ne (mem_singleton.mp (single m)))
        (fun m => disjoint_left.mp st.outside m da)
    obtain ⟨zx,p,_⟩ := record_spec (all d dI)
    exact record_of ((mx _).mp (mem_missing.mp (ha ▸ da)))
      (fun m => co (ha.symm ▸ mem_missing.mpr ((mx _).mpr m))) zx
      (agr.link (mem_compl.mpr out) (mem_compl.mpr free) p) miss
  have deny : Q.record x i c ≠ some z := by
    intro h
    apply req
    refine ⟨old.1,old.2.1,fun _ => ⟨co,.inr ⟨miss,?_⟩⟩⟩
    intro d hd
    by_cases ne : d = i
    · exact ne.symm ▸ h
    exact good d (mem_erase.mpr ⟨ne,hd⟩)
  have eq : first Q x z I c = I.erase i := by
    ext d
    constructor
    · intro h
      obtain ⟨dI,u⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨fun ne => deny (ne ▸ u),dI⟩
    · exact fun h => mem_filter.mpr ⟨(mem_erase.mp h).2,good d h⟩
  exact ⟨c,hc,mem_filter.mpr ⟨mem_compl.mpr co,z,by rw [eq,card_erase_add_one hi]⟩,miss,eq⟩

end
end V6.Persist