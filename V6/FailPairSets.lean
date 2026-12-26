import V6.Claim81
import V6.Forced
import V6.FDirectBase

/-! Losses for two outside labels on the full unreserved palette I.
A table success is tested without the opening bans. We restore the bans
on the smaller palette N before invoking nonflexibility. -/
namespace V6.FailWalk
open Color Finset Row DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} {D : ℕ} {P : Color V D} {x y w t : V}
    {d g i j η : Fin D} {A I N H K : Finset (Fin D)}
    {Z : Finset V} {W : V → Finset (Fin D)}
    {opened : Fin D → Fin D → Prop}

def first (P : Color V D) (x t : V) (I : Finset (Fin D)) (d : Fin D) :=
  I.filter fun i => P.record x i d = some t

def stage (P : Color V D) (x w t : V) (g d i j : Fin D) :=
  Test P x w t ∅ ∅ g d i {i,j}

def second (P : Color V D) (x w t : V) (I : Finset (Fin D)) (g d : Fin D) :=
  I.offDiag.filter fun p =>
    p.1 ∉ first P x t I d ∧ ¬ stage P x w t g d p.1 p.2

def third (P : Color V D) (x w t : V) (I : Finset (Fin D)) (g d : Fin D)
    (opened : Fin D → Fin D → Prop) :=
  I.offDiag.filter fun p =>
    p.1 ∉ first P x t I d ∧ stage P x w t g d p.1 p.2 ∧ ¬ opened p.1 p.2

def Mandatory (P : Color V D) (x w t : V) (I : Finset (Fin D)) (g d : Fin D)
    (opened : Fin D → Fin D → Prop) :=
  ∀ p ∈ I.offDiag, stage P x w t g d p.1 p.2 → ¬ opened p.1 p.2

structure Restricted (P : Color V D) (x w t : V) (I H K N : Finset (Fin D))
    (g d : Fin D) : Prop where
  sub : N ⊆ I
  pad : N.card + 2 = I.card
  free : Disjoint N H
  outside : g ∉ P.missing x
  label : d ∉ P.missing x
  fresh : d ∉ H
  keep : g ∉ H
  absent : P.miss t d
  no : ¬ FixedFlex P x w t H K N g d

theorem first_sub (P : Color V D) (x t : V) (I : Finset (Fin D)) (d : Fin D) :
    first P x t I d ⊆ I := filter_subset _ _

theorem Restricted.realize (h : Restricted P x w t I H K N g d)
    (hi : i ∈ N) (hj : j ∈ N) (ne : i ≠ j)
    (st : stage P x w t g d i j) :
    ({i,j} : Finset (Fin D)) ∈ pairs P x w t H K N g d := by
  have en : Entry P x t H d i :=
    ⟨st.first.absent,h.fresh,st.first.inside,disjoint_left.mp h.free hi,
      st.first.same,st.first.ok⟩
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩,card_pair ne⟩,
    i,st.edge,en,st.diff,Or.inr (Or.inr ⟨h.keep,h.outside,?_⟩)⟩
  rcases st.run with ⟨no,_⟩|⟨_,no,_⟩|⟨_,_,k,ik,_,ki,eq,ok⟩
  · exact (not_mem_empty _ no).elim
  · exact (h.outside no).elim
  have jk : j = k := by
    have m : j ∈ ({i,k} : Finset (Fin D)) := eq ▸ (show j ∈ ({i,j} : Finset (Fin D)) by simp)
    simpa [ne.symm] using m
  subst k
  exact ⟨j,ik,disjoint_left.mp h.free hj,ki,rfl,ok⟩

variable [Fintype V]

theorem forced_extremes (h : Fails P x y η true A I Z W)
    (hf : d ∈ P.forcedSet true A Z W) (t : V) :
    (first P x t I d).card = 0 ∨ (first P x t I d).card = I.card := by
  obtain ⟨z,hz,hd⟩ := mem_biUnion.mp hf
  obtain ⟨_,E,hE,he⟩ := h.endpoints hz hd
  have em : E = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hE)
  have all (i) (hi : i ∈ I) := he i hi (by simp [em])
  by_cases eq : t = z
  · right
    have same : first P x t I d = I :=
      Subset.antisymm (first_sub _ _ _ _ _) (fun i hi =>
        mem_filter.mpr ⟨hi,by rw [eq,all i hi]⟩)
    rw [same]
  left
  apply card_eq_zero.mpr
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨i,hi⟩
  obtain ⟨m,s⟩ := mem_filter.mp hi
  exact eq (Option.some.inj (s.symm.trans (all i m)))

theorem Restricted.entries_sub (h : Restricted P x w t I H K N g d)
    (ins : I ⊆ P.missing x) :
    N \ first P x t I d ⊆ entries P x t H N d := by
  intro i hi
  obtain ⟨ni,ok⟩ := mem_sdiff.mp hi
  have ix := ins (h.sub ni)
  have tx : t ≠ x := by rintro rfl; exact h.label (mem_missing.mpr h.absent)
  have nothit : t ∉ Direct.hit P x d i := fun m =>
    ok (mem_filter.mpr ⟨h.sub ni,(mem_filter.mp m).2⟩)
  refine mem_filter.mpr ⟨ni,h.absent,h.fresh,ix,disjoint_left.mp h.free ni,
    fun a => (h.label a).elim,?_⟩
  rw [Row.convert,if_neg h.label]
  exact Direct.off_hit tx ix h.label h.absent nothit

end
end V6.FailWalk
