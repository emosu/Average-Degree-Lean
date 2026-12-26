import V6.FailUsablePrep

/-! The second opening case determines the two new edges and an
eligible pair in the full image. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l : ℕ} {P Q : Color V D} {x y z w t : V}
    {a e β g d i j : Fin D} {W B K : Finset (Fin D)}

theorem Restored.second (r : Restored P x y z w t a e β g d i j W l)
    (yz : P.edge y z a)
    (wit : P.witness x y z a e false (P.missing x) (P.missing x) (l+1) W)
    (bo : β ∉ P.missing x) (hit : (Dispatch.post P x g d i j).link j β x z) :
    (imageRow P x β g d i j).edge z w i ∧ (imageRow P x β g d i j).edge w t β ∧
      Restore.eligible (imageRow P x β g d i j) x t β i := by
  let C := Dispatch.post P x g d i j
  let S := C.sweep x j β
  have ib : i ≠ β := fun h => bo (h ▸ r.draw.edge)
  obtain ⟨zw,wt,mt⟩ := r.prepared yz wit
  have first : S.miss t β := by
    by_contra no
    exact r.safe (.inr (.inr ⟨bo,zw,wt,mt,.inl no⟩))
  have last : (S.sweep x i β).miss t i := by
    by_contra no
    exact r.safe (.inr (.inr ⟨bo,zw,wt,mt,.inr ⟨first,no⟩⟩))
  have old : S.edge z w β := by
    unfold S C
    rw [sweep_edge,if_neg (not_not.mpr hit)]
    exact zw
  have no : ¬ (S.sweep x i β).edge z w β := by
    intro keep
    have edge : S.edge w t i := (sweep_fixed r.draw.distinct.symm ib).mpr wt
    have link : S.link i β x z := by
      by_contra off
      rw [sweep_edge,if_pos off,Equiv.swap_apply_right] at keep
      exact ib (S.uniq keep old)
    have path : S.link i β x t := (link.tail (.inr old)).tail (.inl edge)
    rw [sweep_miss,if_neg (not_not.mpr path)] at last
    exact exclusive r.term.xt.symm path last first
  obtain ⟨edge,spoke,miss,free⟩ :=
    second_open wt first r.draw.distinct.symm ib.symm old no
  exact ⟨spoke,edge,r.term.xt.symm,⟨w,Color.symm _ edge⟩,
    by rw [imageRow_missing]; exact r.draw.edge,miss,free⟩

end
end V6.FailDraw
