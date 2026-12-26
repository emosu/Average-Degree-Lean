import V6.PrepTest
import V6.Slot
import V6.PatchRow

/-! Extracting two different kinds of choices from the same preparation. -/
namespace V6.Row
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P B Q : Color V D} {x y z t u w : V}
  {a e b g h d r f s i j : Fin D} {H K I O F A S T : Finset (Fin D)}
  {L : Sites V}

variable {n : ℕ}

theorem Flexible.full_choices (fl : Flexible P x w t H K g d n)
    (hn : 4 ≤ n) (kh : K ⊆ H) :
    Slot.Offers (P.missing x) {g,d} ∅ 2 (DoFull P x w t H K g d) := by
  intro C sub sz dj _
  have ng : g ∉ C := fun z => disjoint_left.mp dj z (by simp)
  have nd : d ∉ C := fun z => disjoint_left.mp dj z (by simp)
  obtain ⟨i,S,hT,avoid⟩ := fl C sub (sz.trans hn) ng nd
  have hs := hT.full kh
  obtain ⟨_,_,_,st,_⟩ := hs
  exact ⟨S,hT.full kh,st.inside,st.ic,avoid,by simp⟩

theorem Flexible.single_choices (fl : Flexible P x w t H K g r n)
    (hn : 4 ≤ n) (B : Color V D) :
    Slot.Offers (P.missing x) ({r} \ H) {g} 1 (DoSingle P B x t H K r) := by
  intro C sub sz dj gc
  obtain ⟨_,_,ht,_⟩ := fl ∅ (empty_subset _) (by simp) (by simp) (by simp)
  have ng : g ∉ C := fun z => disjoint_left.mp gc z (by simp)
  have nr : r ∉ C := fun z => disjoint_left.mp dj z (by simp [ht.first.fresh])
  obtain ⟨i,S,hT,avoid⟩ := fl C sub (sz.trans hn) ng nr
  exact ⟨{i},hT.first.single B K,by simpa using hT.first.inside,by simp,
    by simpa using (disjoint_left.mp avoid hT.initial),by simp [Ne.symm hT.diff]⟩

def Extra (P B : Color V D) (x w t : V) (H K : Finset (Fin D))
    (g h r : Fin D) (n : ℕ) : Prop :=
  (r ∈ K ∧ B.miss t r) ∨ (Flexible P x w t H K g r n ∧ r ≠ g ∧ r ≠ h)

theorem Extra.choices (ex : Extra P B x w t H K g h r n) (hn : 4 ≤ n) :
    Slot.Offers (P.missing x) ({r} \ H) {g} 1 (DoSingle P B x t H K r) := by
  rcases ex with ⟨kr,m⟩|⟨fl,_⟩
  · intro C _ _ _ _
    refine ⟨∅,⟨∅,empty_subset _,P,?_,.inr ⟨kr,m⟩⟩,empty_subset _,by simp,by simp,by simp⟩
    exact ⟨Off.identity _ _ _,empty_subset _,by simp,by simp,by simp,by simp,by simp⟩
  · exact fl.single_choices hn B

theorem Extra.edges (ex : Extra P B x w t H K g h r n) (kh : K ⊆ H) :
    g ∉ ({r} : Finset (Fin D)) \ H ∧ h ∉ ({r} : Finset (Fin D)) \ H := by
  rcases ex with ⟨kr,_⟩|⟨_,rg,rh⟩
  · have eq : ({r} : Finset (Fin D)) \ H = ∅ := sdiff_eq_empty_iff_subset.mpr
      (singleton_subset_iff.mpr (kh kr))
    simp [eq]
  · simp [Ne.symm rg, Ne.symm rh]

structure Apart (g d r h f s : Fin D) (H : Finset (Fin D)) : Prop where
  one : Disjoint ({g,d} : Finset (Fin D)) ({r} \ H)
  two : Disjoint ({h,f} : Finset (Fin D)) ({s} \ H)
  both : Disjoint (({g,d} : Finset (Fin D)) ∪ ({r} \ H)) (({h,f} : Finset (Fin D)) ∪ ({s} \ H))
  last : r ≠ s

def Distinct (d r f s : Fin D) : Prop :=
  d ≠ r ∧ f ≠ s ∧ Disjoint ({d,r} : Finset (Fin D)) {f,s}

theorem separate (gh : g ≠ h) (dh : d ≠ h) (fg : f ≠ g)
    (hr : g ∉ ({r} : Finset (Fin D)) \ H ∧ h ∉ ({r} : Finset (Fin D)) \ H)
    (hs : h ∉ ({s} : Finset (Fin D)) \ H ∧ g ∉ ({s} : Finset (Fin D)) \ H)
    (dis : Distinct d r f s) : Apart g d r h f s H := by
  obtain ⟨dr,fs,cross⟩ := dis
  have df : d ≠ f := fun he => disjoint_left.mp cross (mem_insert_self _ _) (by simp [he])
  have ds : d ≠ s := fun he => disjoint_left.mp cross (mem_insert_self _ _) (by simp [he])
  have rf : r ≠ f := fun he => disjoint_left.mp cross (show r ∈ _ by simp) (by simp [he])
  have rs : r ≠ s := fun he => disjoint_left.mp cross (show r ∈ _ by simp) (by simp [he])
  refine ⟨?_,?_,?_,rs⟩
  · exact disjoint_insert_left.mpr ⟨hr.1,by simp [dr]⟩
  · exact disjoint_insert_left.mpr ⟨hs.1,by simp [fs]⟩
  apply disjoint_union_left.mpr
  constructor
  · exact disjoint_union_right.mpr ⟨by simp [Ne.symm gh,Ne.symm dh,Ne.symm df,fg],
      disjoint_insert_left.mpr ⟨hs.2,by simp [ds]⟩⟩
  · exact disjoint_union_right.mpr ⟨(disjoint_insert_left.mpr ⟨hr.2,by simp [Ne.symm rf]⟩).symm,
      Disjoint.mono sdiff_subset sdiff_subset (by simp [Ne.symm rs])⟩

end
end V6.Row
