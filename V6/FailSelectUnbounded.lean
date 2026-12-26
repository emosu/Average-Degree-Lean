import V6.FailSelect

/-! Unbounded deficiency. Move the restrictions from the original
preparation into a bounded set of exceptions in the inside draw. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}

variable {i j : Fin D} {S H K T : Finset (Fin D)}

theorem restore_test (gf : g ∉ H) (df : d ∉ H) (free : Disjoint S H)
    (st : Test P x w t ∅ ∅ g d i S) : Test P x w t H K g d i S := by
  have en : Entry P x t H d i :=
    {st.first with fresh := df,free := disjoint_left.mp free st.initial}
  refine ⟨st.edge,en,st.diff,?_⟩
  rcases st.run with ⟨no,_⟩|⟨_,gx,eq⟩|⟨_,go,j,jx,_,ji,eq,ok⟩
  · exact (not_mem_empty _ no).elim
  · exact .inr (.inl ⟨gf,gx,eq⟩)
  · exact .inr (.inr ⟨gf,go,j,jx,disjoint_left.mp free (by simp [eq]),ji,eq,ok⟩)

theorem inside_test (st : Test P x w t ∅ ∅ g d i S) : S ⊆ P.missing x := by
  rcases st.run with ⟨no,_⟩|⟨_,gx,eq⟩|⟨_,_,j,jx,_,_,eq,_⟩
  · exact (not_mem_empty _ no).elim
  · simp [eq,st.first.inside,gx,insert_subset_iff]
  · simp [eq,st.first.inside,jx,insert_subset_iff]

def Raises (P : Color V D) (x z w t : V) (β g d : Fin D) (H T : Finset (Fin D)) :=
  ∀ i S, Test P x w t ∅ ∅ g d i S → Disjoint S H → Disjoint S T →
    β ∉ P.missing x ∧ LateLoss P x z w t β g d i S

namespace Base
variable (s : Base P x y z w a e β false R W l)
include s

theorem unbounded_nonflex (t₀ : Terminal P x y z w t (excluded P x a e false W) g)
    (op : opening P B x y z w a e R W I O) (ng : g ∉ I ∪ O)
    (dm : d ∈ charges P x w t a e β false R W I O g) :
    ∃ T ⊆ P.missing x, T.card ≤ 12 ∧ g ∉ T ∧ d ∉ T ∧
      ∀ i S, Test P x w t ∅ ∅ g d i S → Disjoint S (excluded P x a e false W) →
        ¬ Disjoint S T := by
  obtain ⟨h,no⟩ := mem_filter.mp dm
  simp only [can,Admits,Bool.false_eq_true,if_false,Flexible] at no
  push_neg at no
  obtain ⟨C,ci,cc,cg,cd,stuck⟩ := no
  obtain ⟨_,u⟩ := mem_sdiff.mp h
  simp only [omissions,mem_insert,mem_union,not_or] at u
  refine ⟨I ∪ C,union_subset op.stage.inside ci,
    (card_union_le _ _).trans (Nat.add_le_add op.stage.ic cc),
    fun h => (mem_union.mp h).elim (fun m => ng (mem_union_left O m)) cg,
    fun h => (mem_union.mp h).elim u.2.2.1 cd,?_⟩
  intro i S st dis hit
  obtain ⟨si,sc⟩ := disjoint_union_right.mp hit
  apply stuck i S _ sc
  refine restore_test ?_ ?_ ?_ st
  · exact fun m => (shield_iff.mp m).elim (fun h => t₀.free (s.protected_subset h)) ng
  · exact fun m => (shield_iff.mp m).elim (fun h => u.2.1 (s.protected_subset h))
      (fun h => (mem_union.mp h).elim u.2.2.1 u.2.2.2)
  · refine disjoint_left.mpr fun c cs cm => ?_
    rcases shield_iff.mp cm with h|h
    · exact disjoint_left.mp dis cs (s.protected_subset h)
    exact (mem_union.mp h).elim (disjoint_left.mp si cs)
      (fun co => disjoint_left.mp op.stage.outside co (inside_test st cs))

theorem unbounded_mandatory (t₀ : Terminal P x y z w t (excluded P x a e false W) g)
    (dm : d ∈ tests P x y z w t a e β false R W g)
    (cl : Closed P x y z w a e β R W Q) (qs : Q.card ≤ 2) (ng : g ∉ Q) (nd : d ∉ Q) :
    ∃ T ⊆ P.missing x, T.card ≤ 2 ∧ g ∉ T ∧ d ∉ T ∧
      Raises P x z w t β g d (excluded P x a e false W) T := by
  refine ⟨Q ∩ P.missing x,inter_subset_right,(card_le_card inter_subset_left).trans qs,
    fun m => ng (mem_inter.mp m).1,fun m => nd (mem_inter.mp m).1,?_⟩
  intro i S st dis free
  have u := (mem_filter.mp dm).1
  simp only [lateLabels,mem_sdiff,union_empty,mem_insert,not_or] at u
  have df : d ∉ restrictions (deny P x R W) Q a e β := by
    intro m
    exact u.2.2 (s.protected_subset ((mem_union.mp ((mem_insert.mp m).resolve_left u.2.1)).resolve_right nd))
  refine ⟨cl.outside.2,cl.loss_test s t₀ ng (restore_test (s.last_free t₀ ng) df ?_ st)⟩
  refine disjoint_left.mpr fun c cs cm => ?_
  have cx := inside_test st cs
  rcases mem_insert.mp cm with h|h
  · exact cl.outside.2 (h ▸ cx)
  exact (mem_union.mp h).elim (fun hc => disjoint_left.mp dis cs (s.protected_subset hc))
    (fun cq => disjoint_left.mp free cs (mem_inter.mpr ⟨cq,cx⟩))

theorem unbounded_extra (t₀ : Terminal P x y z w t (excluded P x a e false W) g)
    (dm : d ∈ tests P x y z w t a e β false R W g) :
    ∃ T ⊆ P.missing x, T.card ≤ 12 ∧ g ∉ T ∧ d ∉ T ∧
      Raises P x z w t β g d (excluded P x a e false W) T := by
  rcases (mem_filter.mp dm).2 with ⟨B,I,O,op,_,ng,m⟩|⟨Q,qs,_,cl,ng,nd,_⟩
  · obtain ⟨T,ti,ts,tg,td,no⟩ := s.unbounded_nonflex t₀ op ng m
    exact ⟨T,ti,ts,tg,td,fun i S st dis hit => (no i S st dis hit).elim⟩
  obtain ⟨T,ti,ts,tg,td,r⟩ := s.unbounded_mandatory t₀ dm cl qs ng nd
  exact ⟨T,ti,by omega,tg,td,r⟩

theorem unbounded_bans (t₀ : Terminal P x y z w t (excluded P x a e false W) g)
    (dm : d ∈ tests P x y z w t a e β false R W g) :
    ∃ T ⊆ P.missing x, T.card ≤ 15 ∧ g ∉ T ∧ d ∉ T ∧
      (excluded P x a e false W ∩ P.missing x) ⊆ T ∧
      ∀ i S, Test P x w t ∅ ∅ g d i S → Disjoint S T →
        β ∉ P.missing x ∧ LateLoss P x z w t β g d i S := by
  obtain ⟨U,ui,us,ug,ud,q⟩ := s.unbounded_extra t₀ dm
  let E := excluded P x a e false W
  have ec : E.card ≤ 3 := by simpa [E] using excluded_bound s
  have ne : d ∉ E := fun m => (mem_sdiff.mp (mem_filter.mp dm).1).2
    (mem_insert_of_mem (mem_union_left _ m))
  refine ⟨(E ∩ P.missing x) ∪ U,union_subset inter_subset_right ui,
    (card_union_le _ _).trans (Nat.add_le_add ((card_le_card inter_subset_left).trans ec) us),
    fun m => (mem_union.mp m).elim (fun h => t₀.free (mem_inter.mp h).1) ug,
    fun m => (mem_union.mp m).elim (fun h => ne (mem_inter.mp h).1) ud,subset_union_left,?_⟩
  intro i S st dis
  obtain ⟨de,du⟩ := disjoint_union_right.mp dis
  exact q i S st (disjoint_left.mpr fun _ cs ce =>
    disjoint_left.mp de cs (mem_inter.mpr ⟨ce,inside_test st cs⟩)) du

end Base
end
end V6.FailSelect
