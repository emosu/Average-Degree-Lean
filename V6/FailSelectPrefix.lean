import V6.FailSelectUnbounded
import V6.FailPrefix

/-! A table-stage loss can be charged to a failure at the preceding
level in the coloring after the first conversion. Marks remain marks. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}

variable [Fintype V] {i : Fin D}

def Persistent (P B : Color V D) (x y z : V) (e : Fin D) (l : ℕ) :=
  z ∈ B.failures x y e false (P.missing x) (P.missing x) l ∧
    (z ∈ P.marks x y → z ∈ B.marks x y)

theorem prefix_of_witness (yz : P.edge y z a)
    (wit : P.witness x y z a e false (P.missing x) (P.missing x) (l+1) W)
    (ix : i ∈ P.missing x) (fi : i ∉ excluded P x a e false W)
    (fd : d ∉ excluded P x a e false W) :
    Persistent P (Row.convert P x d i) x y z e l := by
  simp only [excluded,Bool.false_eq_true,if_false,union_empty,mem_insert,not_or] at fi fd
  let A := P.missing x
  let I := ({i} : Finset (Fin D))
  let O := ({d} : Finset (Fin D)) \ A
  let C := Row.convert P x d i
  have off : Off P C x (I ∪ O) := by
    unfold C Row.convert
    split
    · exact Off.identity _ _ _
    · next no => exact Off.sweep _ _ (by simp [I]) (by simp [O,A,no])
  have st : Stage P C x A ((A \ A) ∪ W) I O 1 2 :=
    ⟨off,singleton_subset_iff.mpr ix,disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2,
      by simp [I,fi.2.2],by simpa using
        (Disjoint.mono_left (sdiff_subset (s:=({d} : Finset (Fin D))) (t:=A))
          (show Disjoint ({d} : Finset (Fin D)) W by simp [fd.2.2])),
      by simp [I],(card_le_card sdiff_subset).trans (by simp)⟩
  have fresh : a ∉ I ∪ O := by simp [I,O,Ne.symm fi.2.1,Ne.symm fd.2.1]
  refine ⟨Persist.unbounded wit yz st fresh,?_⟩
  intro mz
  obtain ⟨c,mx,yz'⟩ := (mem_filter.mp mz).2
  obtain rfl := P.uniq yz yz'
  exact mem_filter.mpr ⟨mem_univ _,a,
    fun h => by obtain ⟨v,ed⟩ := h; exact mx ⟨v,(off.star v a).mp ed⟩,
    (off.keep _ _ _ fresh).mpr yz⟩

theorem Base.prefix (s : Base P x y z w a e β false R W (l+1))
    (ix : i ∈ P.missing x) (fi : i ∉ excluded P x a e false W)
    (fd : d ∉ excluded P x a e false W) :
    Persistent P (Row.convert P x d i) x y z e l :=
  prefix_of_witness s.yz ((s.large rfl) ▸ s.witness) ix fi fd

end
end V6.FailSelect
