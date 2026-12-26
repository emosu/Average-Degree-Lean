import V6.FailSelectClosed

/-! Two actual further sweeps after the preparation. An opening
disjoint from Q would contradict closure, even before padding. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}

variable {i j : Fin D}

theorem Closed.forced_loss (c : Closed P x y z w a e β R W Q)
    (s : Base P x y z w a e β fixed R W l)
    (t₀ : Terminal P x y z w t (excluded P x a e fixed W) g) (ng : g ∉ Q)
    (df : d ∉ restrictions (deny P x R W) Q a e β)
    (fi : i ∉ restrictions (deny P x R W) Q a e β)
    (fj : j ∉ restrictions (deny P x R W) Q a e β)
    (ix : i ∈ P.missing x) (jx : j ∈ P.missing x) (ij : i ≠ j)
    (gin : g ∈ P.missing x → g ∈ ({i,j} : Finset (Fin D)))
    (din : d ∈ P.missing x → d ∈ ({i,j} : Finset (Fin D)))
    (off : Off P B x {g,d,i,j}) (wt : B.edge w t i) (mt : B.miss t j) :
    UnpaidLoss B x z w t β i j := by
  let A : Finset (Fin D) := {i,j}
  let U := ({β,g,d} : Finset (Fin D)) \ P.missing x
  have gf := s.last_free t₀ ng
  simp only [restrictions,mem_insert,not_or] at gf df fi fj
  have zw : B.edge z w β := (off.keep _ _ _ (by
    simp [Ne.symm gf.1,Ne.symm df.1,Ne.symm fi.1,Ne.symm fj.1])).mpr s.zw
  have inc (k : Fin D) (hk : k ∈ ({β,g,d} : Finset (Fin D)))
      (ki : k ∈ P.missing x → k ∈ A) : k ∈ A ∪ U := by
    by_cases inx : k ∈ P.missing x
    · exact mem_union_left _ (ki inx)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hk,inx⟩)
  have sub : ({g,d,i,j} : Finset (Fin D)) ⊆ A ∪ U :=
    insert_subset_iff.mpr ⟨inc g (by simp) gin,insert_subset_iff.mpr
      ⟨inc d (by simp) din,subset_union_left⟩⟩
  have bf : β ∉ protectedSet (deny P x R W) a e ∪ Q := by
    simp [protectedSet,c.outside.1,s.ba,s.free,c.beta]
  have safe : Disjoint (A ∪ U) (protectedSet (deny P x R W) a e ∪ Q) := by
    refine disjoint_union_left.mpr ⟨disjoint_insert_left.mpr
      ⟨fi.2,disjoint_singleton_left.mpr fj.2⟩,Disjoint.mono_left sdiff_subset ?_⟩
    exact disjoint_insert_left.mpr ⟨bf,disjoint_insert_left.mpr
      ⟨gf.2,disjoint_singleton_left.mpr df.2⟩⟩
  have forbid (T : Color V D) (change : Off P T x (A ∪ U)) (k : Fin D) (ka : k ∈ A) :
      ¬ T.edge z w k := by
    intro edge
    have clean := safe
    simp only [protectedSet,disjoint_union_right,disjoint_insert_right] at clean
    obtain ⟨ci,co⟩ := disjoint_union_left.mp clean.1.2.2
    have stage : Stage P T x (P.missing x) (deny P x R W) A U 2 3 :=
      ⟨change,by simp [A,insert_subset_iff,ix,jx],disjoint_left.mpr fun _ h =>
        (mem_sdiff.mp h).2,ci,co,card_le_two,(card_le_card sdiff_subset).trans card_le_three⟩
    exact c.blocked T A U (s.admit stage clean.1.2.1 clean.1.1
      ⟨k,mem_insert_of_mem ka,edge⟩) clean.2.symm
  let B₁ := B.sweep x j β
  let B₂ := B₁.sweep x i β
  have kb : β ∈ A ∪ U := mem_union_right _ (mem_sdiff.mpr ⟨by simp,c.outside.2⟩)
  have ac : Off P B₁ x (A ∪ U) := by
    simpa only [union_idempotent,B₁] using
      (off.expand sub).join (Off.sweep B x (mem_union_left U (show j ∈ A by simp [A])) kb)
  have bc : Off P B₂ x (A ∪ U) := by
    simpa only [union_idempotent,B₂] using
      ac.join (Off.sweep B₁ x (mem_union_left U (show i ∈ A by simp [A])) kb)
  have link₁ : B.link j β x z := by
    by_contra no
    apply forbid B₁ ac j (by simp [A])
    simpa only [B₁,sweep_edge,if_pos no,Equiv.swap_apply_left] using zw
  have zw' : B₁.edge z w β := by
    simpa only [B₁,sweep_edge,if_neg (not_not.mpr link₁)] using zw
  have link₂ : B₁.link i β x z := by
    by_contra no
    apply forbid B₂ bc i (by simp [A])
    simpa only [B₂,sweep_edge,if_pos no,Equiv.swap_apply_left] using zw'
  have wt' : B₁.edge w t i := (sweep_fixed ij fi.1).mpr wt
  have hit : B₁.link i β x t := (link₂.tail (.inr zw')).tail (.inl wt')
  refine ⟨zw,wt,mt,?_⟩
  by_cases first : B₁.miss t β
  · refine .inr ⟨first,?_⟩
    change ¬ (B₁.sweep x i β).miss t i
    rw [sweep_miss,if_neg (not_not.mpr hit)]
    exact fun m => exclusive t₀.xt.symm hit m first
  · exact .inl first

end
end V6.FailSelect
