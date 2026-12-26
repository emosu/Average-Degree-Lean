import V6.PrepCore
import V6.SlotBase

/-! The four rows of the preparation table in Section 2. In every case
the first conversion acts on the missing label alone. If the edge
already has a permitted color (including a special edge in Section 5),
the preparation ends after that conversion. -/
namespace V6.Row
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P B Q : Color V D} {x y z t u w : V}
  {a e b g h d r f s i j : Fin D} {H K I O F A S T : Finset (Fin D)}
  {L : Sites V}

def convert (P : Color V D) (x : V) (d i : Fin D) :=
  if d ∈ P.missing x then P else P.sweep x i d

structure Entry (P : Color V D) (x t : V) (H : Finset (Fin D))
    (d i : Fin D) : Prop where
  absent : P.miss t d
  fresh : d ∉ H
  inside : i ∈ P.missing x
  free : i ∉ H
  same : d ∈ P.missing x → i = d
  ok : (convert P x d i).miss t i

def finish (P : Color V D) (x : V) (d i g j : Fin D) :=
  ((convert P x d i).sweep x i g).sweep x j g

/-- S is the inside palette used. In the special case the untouched
edge is allowed to keep its protected color. -/
structure Test (P : Color V D) (x w t : V) (H K : Finset (Fin D))
    (g d i : Fin D) (S : Finset (Fin D)) : Prop where
  edge : P.edge w t g
  first : Entry P x t H d i
  diff : i ≠ g
  run :
    (g ∈ K ∧ S = {i}) ∨
    (g ∉ H ∧ g ∈ P.missing x ∧ S = {g,i}) ∨
    (g ∉ H ∧ g ∉ P.missing x ∧
     ∃ j ∈ P.missing x, j ∉ H ∧ j ≠ i ∧ S = {i,j} ∧
       ((convert P x d i).sweep x i g).miss t g ∧
       (finish P x d i g j).edge w t i ∧ (finish P x d i g j).miss t j)

def Flexible (P : Color V D) (x w t : V) (H K : Finset (Fin D))
    (g d : Fin D) (n : ℕ) : Prop :=
  ∀ C : Finset (Fin D), C ⊆ P.missing x → C.card ≤ n → g ∉ C → d ∉ C →
    ∃ i S, Test P x w t H K g d i S ∧ Disjoint S C

/-- Wrappers forget the outside palette but record its only possible labels. -/
def DoFull (P : Color V D) (x w t : V) (H K : Finset (Fin D)) (g d : Fin D)
    (S : Finset (Fin D)) : Prop :=
  ∃ J ⊆ ({g,d} : Finset (Fin D)), Full P x w t H K S J

def DoSingle (P B : Color V D) (x t : V) (H K : Finset (Fin D)) (r : Fin D)
    (S : Finset (Fin D)) : Prop :=
  ∃ J ⊆ ({r} : Finset (Fin D)) \ H, Single P B x t r H K S J

theorem Off.expand {U : Finset (Fin D)} (q : Off P Q x S) (sub : S ⊆ U) :
    Off P Q x U :=
  ⟨q.adj,fun y z i ni => q.keep y z i (fun m => ni (sub m)),q.star⟩

theorem Off.identity (P : Color V D) (x : V) (S : Finset (Fin D)) :
    Off P P x S := ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem conversion_off (_en : Entry P x t H d i) (hi : i ∈ T) (hd : d ∈ T) :
    Off P (convert P x d i) x T := by
  unfold convert
  split
  · exact Off.identity _ _ _
  · exact Off.sweep _ _ hi hd

theorem Entry.single (en : Entry P x t H d i) (B : Color V D) (K : Finset (Fin D)) :
    DoSingle P B x t H K d {i} := by
  let J := ({d} : Finset (Fin D)) \ P.missing x
  have jd : ∀ l ∈ J, l = d := fun _ h => mem_singleton.mp (mem_sdiff.mp h).1
  have sd : J ⊆ ({d} : Finset (Fin D)) \ H := by
    intro l hl
    rw [jd l hl]
    simp [en.fresh]
  have hz : Disjoint J H := disjoint_left.mpr fun l hl => by rw [jd l hl]; exact en.fresh
  have hi : i ∈ ({i} : Finset (Fin D)) ∪ J := by simp
  have hd : d ∈ ({i} : Finset (Fin D)) ∪ J := by
    by_cases h : d ∈ P.missing x
    · rw [en.same h]; simp
    · simp [J,h]
  refine ⟨J,sd,convert P x d i,⟨conversion_off en hi hd,?_,?_,?_,hz,?_,?_⟩,
    Or.inl ⟨i,by simp,en.ok⟩⟩
  · simpa using en.inside
  · exact disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  · simp [en.free]
  · simp
  · exact (card_le_card (sdiff_subset)).trans (by simp)

theorem Test.initial (ht : Test P x w t H K g d i S) : i ∈ S := by
  rcases ht.run with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,j,_,_,_,rfl,_⟩ <;> simp

theorem Test.full (ht : Test P x w t H K g d i S) (kh : K ⊆ H) : DoFull P x w t H K g d S := by
  let U := if g ∈ K then ({d} : Finset (Fin D)) else ({g,d} : Finset (Fin D))
  let J := U \ P.missing x
  have en := ht.first
  have sub : J ⊆ ({g,d} : Finset (Fin D)) := by
    refine sdiff_subset.trans ?_
    unfold U; split <;> simp
  have sz : J.card ≤ 2 :=
    (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have dd : d ∉ P.missing x → d ∈ J := by
    intro he
    apply mem_sdiff.mpr
    refine ⟨?_,he⟩
    unfold U; split <;> simp
  have hi := ht.initial
  have hd : d ∈ S ∪ J := by
    by_cases h : d ∈ P.missing x
    · exact mem_union_left _ ((en.same h) ▸ hi)
    · exact mem_union_right _ (dd h)
  have cv := conversion_off en (mem_union_left J hi) hd
  have cd : d ≠ g := by rintro rfl; exact en.absent ⟨_,P.symm ht.edge⟩
  have ge : (convert P x d i).edge w t g := by
    unfold convert; split
    · exact ht.edge
    · exact (sweep_fixed ht.diff.symm cd.symm).mpr ht.edge
  have js : Disjoint J (P.missing x) := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have jh : Disjoint J H := by
    apply disjoint_left.mpr
    intro l hl
    rcases mem_insert.mp (sub hl) with rfl|q
    · by_cases hk : l ∈ K
      · have he := (mem_sdiff.mp hl).1
        simp [U,hk,cd.symm] at he
      rcases ht.run with h|h|h
      · exact (hk h.1).elim
      · exact h.1
      · exact h.1
    · rw [mem_singleton.mp q]; exact en.fresh
  refine ⟨J,sub,?_⟩
  rcases ht.run with ⟨kg,eq⟩|⟨ng,ig,eq⟩|⟨ng,og,j,ij,nj,_,eq,_,e',m'⟩
  · exact ⟨_,⟨cv,by simpa [eq] using en.inside,js,by simp [eq,en.free],jh,
      by simp [eq],sz⟩,⟨g,mem_union_left _ kg,ge⟩,⟨i,hi,en.ok⟩⟩
  · exact ⟨_,⟨cv,by simp [eq,insert_subset_iff,ig,en.inside],js,by simp [eq,ng,en.free],jh,
      by rw [eq]; exact (card_insert_le _ _).trans (by simp),sz⟩,
        ⟨g,by simp [eq],ge⟩,⟨i,hi,en.ok⟩⟩
  · have nk : g ∉ K := by
      intro kg
      exact ng (kh kg)
    have hg : g ∈ S ∪ J := by simp [J,U,nk,og]
    have hj : j ∈ S := by simp [eq]
    have p := Off.sweep (convert P x d i) x (mem_union_left J hi) hg
    have q := Off.sweep ((convert P x d i).sweep x i g) x (mem_union_left J hj) hg
    have of' : Off P (finish P x d i g j) x (S ∪ J) := by
      simpa only [union_idempotent,finish] using ((cv.join p).join q)
    exact ⟨_,⟨of',by simp [eq,insert_subset_iff,ij,en.inside],js,by simp [eq,nj,en.free],jh,
      by rw [eq]; exact (card_insert_le _ _).trans (by simp),sz⟩,
        ⟨i,mem_union_right _ hi,e'⟩,⟨j,hj,m'⟩⟩

end
end V6.Row
