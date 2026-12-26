import V6.FailSelectOpen

/-! Fixed deficiency. Each label in tests gives either a restriction
of the pair experiment to the padded palette, or a compulsory loss from
the two further sweeps when the table itself succeeds. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}

open FailWalk
variable {i j : Fin D} {S : Finset (Fin D)}

theorem fixed_outside (f : d ∉ excluded P x a e true W) : d ∉ P.missing x :=
  fun m => f (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ m)))

theorem fixed_test_info (dm : d ∈ tests P x y z w t a e β true R W g) :
    P.miss t d ∧ d ∉ P.missing x ∧ d ≠ β ∧ d ∉ excluded P x a e true W := by
  obtain ⟨h,_⟩ := mem_filter.mp dm
  simp only [lateLabels,mem_sdiff,mem_missing,union_empty,mem_insert,not_or] at h
  exact ⟨h.1,fixed_outside h.2.2,h.2⟩

namespace Base
variable (s : Base P x y z w a e β true R W l)
include s

theorem fixed_free (ir : i ∈ R) : i ∉ protectedSet (deny P x R W) a e := by
  have ix := s.inside ir
  have ie : i ≠ e := fun eq =>
    s.blank.block.disj s.blank.ne s.blank.empty (mem_missing.mp (eq ▸ ix)) s.my
  have ia : i ≠ a := fun eq => s.unmarked rfl (eq ▸ ix)
  have iw : i ∉ W := fun m => disjoint_left.mp (s.witness_info.2.2.2 rfl) m ix
  simp [protectedSet,deny,ie,ia,ir,iw]

theorem fixed_restricted (t₀ : Terminal P x y z w t (excluded P x a e true W) g)
    (op : opening P B x y z w a e R W I O) (pd : padOK true I) (ng : g ∉ I ∪ O)
    (dm : d ∈ charges P x w t a e β true R W I O g) :
    Restricted P x w t R (shield (deny P x R W) I O a e) (insert e (insert a I))
      (R \ I) g d := by
  obtain ⟨h,no⟩ := mem_filter.mp dm
  simp only [omissions,mem_sdiff,mem_missing,mem_insert,mem_union,not_or] at h
  refine ⟨sdiff_subset,?_,?_,fixed_outside t₀.free,fixed_outside h.2.2.1,
    fun m => (shield_iff.mp m).elim (fun h' => h.2.2.1 (s.protected_subset h'))
      (fun uv => (mem_union.mp uv).elim h.2.2.2.1 h.2.2.2.2),
    fun m => (shield_iff.mp m).elim (fun h' => t₀.free (s.protected_subset h')) ng,
    h.1,by simpa only [can,Admits,if_true] using no⟩
  · rw [card_sdiff (inside_open op),← pd rfl]
    exact Nat.sub_add_cancel (card_le_card (inside_open op))
  · refine disjoint_left.mpr fun i hi hm => ?_
    obtain ⟨ir,ni⟩ := mem_sdiff.mp hi
    exact (shield_iff.mp hm).elim (s.fixed_free ir) fun m =>
      (mem_union.mp m).elim ni fun io => disjoint_left.mp op.stage.outside io (s.inside ir)

theorem fixed_mandatory (t₀ : Terminal P x y z w t (excluded P x a e true W) g)
    (dm : d ∈ tests P x y z w t a e β true R W g) (dq : Disjoint Q (P.missing x))
    (cl : Closed P x y z w a e β R W Q) (ng : g ∉ Q) (nd : d ∉ Q) :
    Mandatory P x w t R g d (actual_open P x z w t β g d) := by
  intro p hp st success
  obtain ⟨ir,jr,ne⟩ := mem_offDiag.mp hp
  obtain ⟨_,_,db,df⟩ := fixed_test_info dm
  let H := restrictions (deny P x R W) Q a e β
  have inside_fresh (c) (cr : c ∈ R) : c ∉ H := by
    intro m
    rcases mem_insert.mp m with h|h
    · exact cl.outside.2 (h ▸ s.inside cr)
    exact (mem_union.mp h).elim (s.fixed_free cr) (fun q => disjoint_left.mp dq q (s.inside cr))
  have fresh : d ∉ H := by
    intro m
    exact df (s.protected_subset ((mem_union.mp ((mem_insert.mp m).resolve_left db)).resolve_right nd))
  have en : Entry P x t H d p.1 :=
    ⟨st.first.absent,fresh,s.inside ir,inside_fresh _ ir,st.first.same,st.first.ok⟩
  have go := fixed_outside t₀.free
  have act : Test P x w t H {a,e} g d p.1 {p.1,p.2} := by
    refine ⟨st.edge,en,st.diff,.inr (.inr ⟨s.last_free t₀ ng,go,?_⟩)⟩
    rcases st.run with ⟨h,_⟩|⟨_,h,_⟩|⟨_,_,k,_,_,_,eq,ok⟩
    · exact (not_mem_empty _ h).elim
    · exact (go h).elim
    have jk : p.2 = k := by
      have hi : p.2 ∈ ({p.1,k} : Finset (Fin D)) := eq ▸ (by simp : p.2 ∈ ({p.1,p.2} : Finset (Fin D)))
      simpa [ne.symm] using hi
    subst k
    exact ⟨p.2,s.inside jr,inside_fresh _ jr,ne.symm,rfl,ok⟩
  rcases cl.loss_test s t₀ ng act with ⟨h,_⟩ | ⟨_,k,_,_,eq,loss⟩
  · exact go h
  have jk : p.2 = k := by
    have hi : p.2 ∈ ({p.1,k} : Finset (Fin D)) := eq ▸ (by simp : p.2 ∈ ({p.1,p.2} : Finset (Fin D)))
    simpa [ne.symm] using hi
  subst k
  exact success ⟨cl.outside.2,loss⟩

theorem fixed_charged (t₀ : Terminal P x y z w t (excluded P x a e true W) g)
    (dm : d ∈ tests P x y z w t a e β true R W g) :
    Charged P x w t R g d (actual_open P x z w t β g d) := by
  rcases (mem_filter.mp dm).2 with ⟨B,I,O,op,pd,ng,charge⟩|⟨Q,_,dq,cl,ng,nd,_⟩
  · exact .inr ⟨_,_,_,s.fixed_restricted t₀ op pd ng charge⟩
  · exact .inl (s.fixed_mandatory t₀ dm (dq rfl) cl ng nd)

end Base
end
end V6.FailSelect
