import V6.FailUsableImage

/-! A permitted restoration uses at most two additional colors. Its
support is explicit, so it can be combined with every other path. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l : ℕ} {P Q : Color V D} {x y z w t : V}
    {a e β g d i j : Fin D} {W B K : Finset (Fin D)}

omit [Fintype V] in
theorem restore_off (out : β ∉ P.missing x) (wt : P.edge w t β)
    (ready : Restore.can P x t β B) :
    ∃ L : Finset (Fin D), L.card ≤ 2 ∧ Disjoint L B ∧
      ∃ ν ∈ L, ν ∈ P.missing x ∧ ∃ Q : Color V D,
        Off P Q x (insert β L) ∧ Q.edge w t ν := by
  obtain ⟨ν,hν,C,pre,_,no⟩ := ready
  obtain ⟨ix,ib⟩ := mem_sdiff.mp hν
  have bi : β ≠ ν := fun h => out (h.symm ▸ ix)
  have ok : C.edge t w β := by
    rcases pre with rfl|⟨c,hc,rfl⟩
    · exact Color.symm _ wt
    have bc : β ≠ c := fun h => (mem_sdiff.mp hc).2
      (mem_union_right _ (mem_insert.mpr (.inl h.symm)))
    exact (sweep_fixed bi bc).mpr (P.symm wt)
  have edge : (C.sweep x ν β).edge w t ν := by
    apply Color.symm
    rw [sweep_edge,if_pos no,Equiv.swap_apply_left]
    exact ok
  rcases pre with rfl|⟨c,hc,rfl⟩
  · exact ⟨{ν},by simp,by simp [ib],ν,by simp,ix,_,Off.sweep _ _ (by simp) (by simp),edge⟩
  have cb : c ∉ B := fun h => (mem_sdiff.mp hc).2
    (mem_union_right _ (mem_insert_of_mem h))
  let K : Finset (Fin D) := insert β {ν,c}
  have step := Off.sweep P x (show ν ∈ K by simp [K]) (show c ∈ K by simp [K])
  have last := Off.sweep (P.sweep x ν c) x (show ν ∈ K by simp [K]) (show β ∈ K by simp [K])
  exact ⟨{ν,c},(card_insert_le _ _).trans (by simp),by simp [ib,cb],ν,by simp,ix,_,
    by simpa only [union_idempotent] using step.join last,edge⟩

theorem Usable.restore (h : Usable P x y z w t a e β g d i j W l)
    (yz : P.edge y z a)
    (wit : P.witness x y z a e false (P.missing x) (P.missing x) (l+1) W)
    (bo : β ∉ B) (sz : B.card ≤ 90)
    (out : β ∉ P.missing x) (hit : (Dispatch.post P x g d i j).link j β x z) :
    ∃ L : Finset (Fin D), L.card ≤ 2 ∧ Disjoint L B ∧
      ∃ ν ∈ L, ν ∈ P.missing x ∧ ∃ Q : Color V D,
        Off (imageRow P x β g d i j) Q x (insert β L) ∧ Q.edge z w i ∧ Q.edge w t ν := by
  let C := imageRow P x β g d i j
  obtain ⟨spoke,last,elig⟩ := h.1.second yz wit out hit
  have bi : β ≠ i := fun m => out (m.symm ▸ h.1.draw.edge)
  have ok : Restore.can C x t β (insert i B) := by
    by_contra no
    apply h.2 out hit
    exact ⟨elig,insert i B,(card_insert_le _ _).trans (by omega),
      mem_insert_self _ _,by simp [bi,bo],no⟩
  have mo : β ∉ C.missing x := by rw [show C.missing x = _ from imageRow_missing _ _ _ _ _ _ _]; exact out
  obtain ⟨L,bd,dis,ν,hν,ix,Q,off,edge⟩ := restore_off mo last ok
  have il : i ∉ L := fun m => disjoint_left.mp dis m (mem_insert_self _ _)
  rw [show C.missing x = _ from imageRow_missing _ _ _ _ _ _ _] at ix
  exact ⟨L,bd,Disjoint.mono_right (subset_insert _ _) dis,ν,hν,ix,Q,off,
    (off.keep _ _ _ (by simp [bi.symm,il])).mpr spoke,edge⟩

end
end V6.FailDraw
