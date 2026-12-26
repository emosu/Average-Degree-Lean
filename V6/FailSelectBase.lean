import V6.Claim81
import V6.RetainDiscard

/-! Section 8. A row starts at the failure z. R is the inside test set
after removing the reserve. W is either empty or the one witness. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}


def deny (P : Color V D) (x : V) (R W : Finset (Fin D)) :=
  (P.missing x \ R) ∪ W

def excluded (P : Color V D) (x : V) (a e : Fin D) (fixed : Bool) (W : Finset (Fin D)) :=
  insert e (insert a (W ∪ if fixed then P.missing x else ∅))

structure Base (P : Color V D) (x y z w : V) (a e β : Fin D)
    (fixed : Bool) (R W : Finset (Fin D)) (l : ℕ) : Prop where
  blank : P.Blank x y
  xz : x ≠ z
  xw : x ≠ w
  yw : y ≠ w
  yz : P.edge y z a
  zw : P.edge z w β
  my : P.miss y e
  witness : P.witness x y z a e fixed (P.missing x) R l W
  inside : R ⊆ P.missing x
  large : fixed = false → R = P.missing x
  unmarked : fixed = true → a ∉ P.missing x
  size : fixed = true → 11 ≤ R.card
  free : β ∉ deny P x R W

abbrev opening (P B : Color V D) (x y z w : V) (a e : Fin D)
    (R W I O : Finset (Fin D)) :=
  Admit P B x y z w a e (deny P x R W) I O

def padOK (fixed : Bool) (I : Finset (Fin D)) : Prop :=
  fixed = true → I.card = 2

namespace Base
variable (s : Base P x y z w a e β fixed R W l)
include s

theorem witness_info : a ∉ W ∧ e ∉ W ∧ W.card ≤ 1 ∧
    (fixed = true → Disjoint W (P.missing x)) := by
  rcases s.witness with ⟨_,rfl⟩ | ⟨_,c,rfl,req,_⟩
  · simp
  simp only [mem_singleton,card_singleton,disjoint_singleton_left]
  exact ⟨Ne.symm req.1,Ne.symm req.2.1,le_rfl,fun f => (req.2.2 f).1⟩

theorem forbid : a ∉ deny P x R W ∧ e ∉ deny P x R W := by
  have ep : e ∉ P.missing x :=
    fun m => s.blank.block.disj s.blank.ne s.blank.empty (mem_missing.mp m) s.my
  have an : a ∉ P.missing x \ R := by
    cases fixed
    · rw [s.large rfl]; simp
    exact fun h => s.unmarked rfl (mem_sdiff.mp h).1
  simp only [deny,mem_union,not_or]
  exact ⟨⟨an,s.witness_info.1⟩,fun h => ep (mem_sdiff.mp h).1,s.witness_info.2.1⟩

theorem ba : β ≠ a := by
  rintro rfl
  exact s.yw (P.det (P.symm s.yz) s.zw)

theorem admit (st : Stage P B x (P.missing x) (deny P x R W) I O 2 3)
    (af : a ∉ I ∪ O) (ef : e ∉ I ∪ O) (last : ∃ b ∈ insert e I, B.edge z w b) :
    opening P B x y z w a e R W I O :=
  ⟨st,af,ef,(st.off.keep _ _ _ af).mpr s.yz,(st.off.miss ef).mpr s.my,last⟩

theorem ready_admit (rd : Ready P x e β) :
    opening P P x y z w a e R W (initial e β) ∅ := by
  by_cases be : β = e
  · rw [initial, if_pos be]
    exact s.admit ⟨Off.identity _ _ _,empty_subset _,by simp,by simp,by simp,by simp,by simp⟩
      (by simp) (by simp) ⟨β,by simp [be],s.zw⟩
  · rw [initial,if_neg be]
    have ib := (mem_insert.mp rd).resolve_left be
    exact s.admit ⟨Off.identity _ _ _,singleton_subset_iff.mpr ib,by simp,by simp [s.free],
      by simp,by simp,by simp⟩ (by simp [Ne.symm s.ba]) (by simp [Ne.symm be])
      ⟨β,by simp,s.zw⟩

omit s in
theorem inside_open (op : opening P B x y z w a e R W I O) : I ⊆ R := by
  intro i hi
  by_contra ni
  exact disjoint_left.mp op.stage.avoidI hi
    (mem_union_left _ (mem_sdiff.mpr ⟨op.stage.inside hi,ni⟩))

/-- Fixed openings can always be padded without disturbing any two
specified colors. In the unbounded range there is no padding. -/
theorem pad (op : opening P B x y z w a e R W I O)
    (qs : Q.card ≤ 2) (dis : Disjoint Q (I ∪ O)) :
    ∃ J, I ⊆ J ∧ opening P B x y z w a e R W J O ∧ padOK fixed J ∧
      Disjoint Q (J ∪ O) := by
  cases fixed
  · exact ⟨I,Subset.refl _,op,by simp [padOK],dis⟩
  have avail : 2 ≤ (R \ Q).card :=
    (show 2 ≤ R.card - Q.card by have := s.size rfl; omega).trans (le_card_sdiff _ _)
  have sub : I ⊆ R \ Q := fun _ hi => mem_sdiff.mpr ⟨inside_open op hi,
    fun q => disjoint_left.mp dis q (mem_union_left _ hi)⟩
  obtain ⟨J,ij,js,sz⟩ := exists_subsuperset_card_eq sub op.stage.ic avail
  have jx : J ⊆ P.missing x := (js.trans sdiff_subset).trans s.inside
  have jf : Disjoint J (deny P x R W) := by
    refine disjoint_left.mpr fun _ hj hm => ?_
    rcases mem_union.mp hm with h | h
    · exact (mem_sdiff.mp h).2 (mem_sdiff.mp (js hj)).1
    · exact disjoint_left.mp (s.witness_info.2.2.2 rfl) h (jx hj)
  have off := op.stage.off.expand (union_subset_union ij (Subset.refl O))
  obtain ⟨b,bk,be⟩ := op.last
  refine ⟨J,ij,s.admit
    ⟨off,jx,op.stage.outside,jf,op.stage.avoidO,sz.le,op.stage.oc⟩ ?_ ?_
    ⟨b,mem_insert.mpr ((mem_insert.mp bk).imp_right fun hi => ij hi),be⟩,fun _ => sz,?_⟩
  · exact fun m => (mem_union.mp m).elim (fun h => s.unmarked rfl (jx h))
      (fun o => op.af (mem_union_right I o))
  · exact fun m => (mem_union.mp m).elim (fun h =>
      s.blank.block.disj s.blank.ne s.blank.empty (mem_missing.mp (jx h)) s.my)
      (fun o => op.ef (mem_union_right I o))
  · exact disjoint_union_right.mpr ⟨disjoint_right.mpr fun _ hj =>
      (mem_sdiff.mp (js hj)).2,(disjoint_union_right.mp dis).2⟩

end Base
end
end V6.FailSelect
