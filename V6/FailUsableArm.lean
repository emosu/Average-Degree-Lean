import V6.FailUsableRestore

/-! The usable path operation for the four-path argument.
Inside rows need no opening. Either the first sweep opens an outside row,
or the final color is restored within the chosen avoidance budget. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l : ℕ} {P Q : Color V D} {x y z w t : V}
    {a e β g d i j : Fin D} {W B K : Finset (Fin D)}

theorem Usable.arm (h : Usable P x y z w t a e β g d i j W l)
    (yz : P.edge y z a)
    (wit : P.witness x y z a e false (P.missing x) (P.missing x) (l+1) W)
    (bo : β ∉ B) (go : g ∉ B) (sz : B.card ≤ 90)
    (dis : Disjoint ({d,i,j} : Finset (Fin D)) B) :
    ∃ K : Finset (Fin D), Disjoint K B ∧ K.card ≤ 7 ∧ ∃ Q : Color V D, Off P Q x K ∧
      ∃ b ∈ K, ∃ c ∈ K, P.miss x b ∧ P.miss x c ∧ Q.edge z w b ∧ Q.edge w t c := by
  let K : Finset (Fin D) := {β,g,d,i,j}
  have small : K.card ≤ 5 := by
    have p := card_insert_le β ({g,d,i,j} : Finset (Fin D))
    have q := card_insert_le g ({d,i,j} : Finset (Fin D))
    have r := card_insert_le d ({i,j} : Finset (Fin D))
    have s := card_insert_le i ({j} : Finset (Fin D))
    rw [card_singleton] at s
    unfold K
    omega
  have clean : Disjoint K B :=
    disjoint_insert_left.mpr ⟨bo,disjoint_insert_left.mpr ⟨go,dis⟩⟩
  let C := Dispatch.post P x g d i j
  have ofC : Off P C x K := (post_off _ _ _ _ _ _).expand (subset_insert _ _)
  obtain ⟨zw,wt,_⟩ := h.1.prepared yz wit
  have mi := mem_missing.mp h.1.draw.edge
  have mj := mem_missing.mp h.1.draw.miss
  by_cases out : β ∈ P.missing x
  · exact ⟨K,clean,by omega,C,ofC,β,by simp [K],i,by simp [K],mem_missing.mp out,mi,zw,wt⟩
  by_cases hit : C.link j β x z
  · obtain ⟨L,ll,lb,ν,hν,mν,Q,off,spoke,last⟩ := h.restore yz wit bo sz out hit
    have place : K ∪ insert β L ⊆ K ∪ L := by
      intro v hv
      rcases mem_union.mp hv with m|m
      · exact mem_union_left _ m
      rcases mem_insert.mp m with rfl|m
      · exact mem_union_left _ (by simp [K])
      exact mem_union_right _ m
    exact ⟨K ∪ L,disjoint_union_left.mpr ⟨clean,lb⟩,
      (card_union_le _ _).trans (by omega),Q,
      ((imageRow_off _ _ _ _ _ _ _).join off).expand place,
      i,mem_union_left _ (by simp [K]),ν,mem_union_right _ hν,
      mi,mem_missing.mp mν,spoke,last⟩
  have move := Off.sweep C x (show j ∈ K by simp [K]) (show β ∈ K by simp [K])
  have ib : i ≠ β := fun eq => out (eq ▸ h.1.draw.edge)
  refine ⟨K,clean,by omega,C.sweep x j β,by simpa only [union_idempotent] using ofC.join move,
    j,by simp [K],i,by simp [K],mj,mi,?_,(sweep_fixed h.1.draw.distinct.symm ib).mpr wt⟩
  rw [sweep_edge,if_pos hit,Equiv.swap_apply_left]
  exact zw

end
end V6.FailDraw
