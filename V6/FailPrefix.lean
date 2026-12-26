import V6.RowMove
import V6.Level
import V6.FailPairSum
namespace V6.Persist
open Color Row Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
  {x y z v u t : V} {e a i c ξ : Fin D} {j l : ℕ} {fixed : Bool}
  {A I H O W F : Finset (Fin D)}

omit [Fintype V] in
theorem extend_move (st : Stage P Q x A ((A \ I) ∪ F) H O 1 2)
    (mv : Q.levelMove x y a e fixed A I j F) :
    P.levelMove x y a e fixed A I (j+1) F := by
  obtain ⟨v,ed,K,ka,ke,dis,out,ins,B,same,miss,agr⟩ := mv
  refine ⟨v,(st.off.star _ _).mp ed, K ∪ (H ∪ O),mem_union_left _ ka,mem_union_left _ ke,
    disjoint_union_left.mpr ⟨dis,disjoint_union_left.mpr ⟨st.avoidI,st.avoidO⟩⟩,?_,?_,B,?_,miss,?_⟩
  · have sub : (K ∪ (H ∪ O)) \ A ⊆ (K \ A) ∪ O := by
      intro c hc
      simp only [mem_sdiff,mem_union] at hc ⊢
      exact hc.1.elim (fun k => .inl ⟨k,hc.2⟩)
        (fun h => .inr (h.resolve_left fun b => hc.2 (st.inside b)))
    have := (card_le_card sub).trans (card_union_le _ _)
    have := st.oc
    omega
  · intro uf
    have sub : (K ∪ (H ∪ O)) ∩ A ⊆ (K ∩ A) ∪ H := by
      intro c hc
      simp only [mem_inter,mem_union] at hc ⊢
      exact hc.1.elim (fun k => .inl ⟨k,hc.2⟩)
        (fun h => .inr (h.resolve_right fun b => disjoint_left.mp st.outside b hc.2))
    have := (card_le_card sub).trans (card_union_le _ _)
    have := st.ic
    have := ins uf
    omega
  · intro r s
    rw [same,aug,aug,st.off.adj]
  · intro r s c hc
    simp only [mem_compl,mem_union,not_or] at hc
    exact (st.off.keep r s c (by simp [hc.2])).symm.trans (agr _ _ _ (mem_compl.mpr hc.1))

omit [Fintype V] in
theorem persists (fw : P.witness x y z a e fixed A I (j+1) W)
    (st : Stage P Q x A ((A \ I) ∪ W) H O 1 2)
    (still : ∀ c ∈ W, Q.required x z a e fixed A I c) :
    ¬ Q.success x y z a e fixed A I j := by
  rintro ⟨start,all⟩
  rcases fw with ⟨no,rfl⟩|⟨_,c,rfl,_,no⟩
  · exact no (extend_move st start)
  · exact no (extend_move st (all c (still _ (mem_singleton_self _))))

theorem unbounded (fw : P.witness x y z a e false A A (j+1) W)
    (edge : P.edge y z a) (st : Stage P Q x A ((A \ A) ∪ W) H O 1 2)
    (avoid : a ∉ H ∪ O) :
    z ∈ Q.failures x y e false A A j := by
  have ed := (st.off.keep _ _ _ avoid).mpr edge
  refine mem_filter.mpr ⟨mem_univ _,a,ed,persists fw st ?_,.inl rfl⟩
  intro c hc
  rcases fw with ⟨_,rfl⟩|⟨_,ξ,rfl,req,_⟩
  · simp at hc
  rw [mem_singleton] at hc
  exact hc.symm ▸ (show Q.required x z a e false A A ξ from ⟨req.1,req.2.1,by simp⟩)

end
end V6.Persist