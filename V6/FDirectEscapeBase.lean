import V6.FDirect
import V6.RetainDiscard
import V6.EscapeCosts

/-! A common interface for the nonflexible tests with fixed edge and
absence labels. Even the protected set may vary between terminals. -/
namespace V6.DCount.Direct
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x w t : V}
    {g d i j c : Fin D} {A O S : Finset (Fin D)} {U : Finset V} {B : V → Finset (Fin D)}

def BlockedList (P : Color V D) (x : V) (A : Finset (Fin D))
    (g d : Fin D) (U : Finset V) (B : V → Finset (Fin D)) : Prop :=
  ∀ t ∈ U, t ≠ x ∧ P.miss t d ∧ ∃ w F a e, P.edge w t g ∧
    g ∉ protectedSet F a e ∧ d ∉ protectedSet F a e ∧
    Disjoint A (protectedSet F a e) ∧ Blocked P x w t F a e g d (B t)

omit [Fintype V] in
theorem BlockedList.small (h : BlockedList P x A g d U B) (t) (ht : t ∈ U) :
    (B t).card ≤ 6 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,bl⟩ := h t ht
  exact bl.small

theorem BlockedList.reject (h : BlockedList P x A g d U B) (ht : t ∈ U)
    (sub : S ⊆ A) (avoid : Disjoint S (B t)) (i : Fin D) :
    t ∈ bad P x g d i S := by
  obtain ⟨tx,m,w,F,a,e,eg,fg,fd,ds,bl⟩ := h t ht
  exact mem_filter.mpr ⟨mem_univ _,tx,m,w,protectedSet F a e,{a,e},eg,fg,fd,
    ds.mono_left sub,fun test => bl.hit i S test avoid⟩

theorem BlockedList.both_inside (h : BlockedList P x A g d U B)
    (sub : A ⊆ P.missing x) (hg : g ∈ A) (hd : d ∈ A) : U = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨t,ht⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,bl⟩ := h t ht
  have hs : ({g,d} : Finset (Fin D)) ⊆ A := by simp [insert_subset_iff,hg,hd]
  have q := h.reject ht hs (by simp [bl.freeG,bl.freeD]) d
  simp [inside (sub hg) (sub hd)] at q

def early (P : Color V D) (x : V) (g d i : Fin D) : Finset V :=
  hit P x d i ∪ lost (P.sweep x i d) x g i

theorem early_le (hi : i ∈ P.missing x) (hg : g ∉ P.missing x) (d : Fin D) :
    (early P x g d i).card ≤ 2 := by
  apply (card_union_le _ _).trans
  have same : (P.sweep x i d).missing x = P.missing x := by
    ext l; simp only [mem_missing,sweep_at_x]
  have h := complementary (P:=P.sweep x i d) (x:=x) (i:=i) (c:=g)
    (by rwa [same]) (by rwa [same])
  have h1 := hit_one P x d i
  omega

private theorem lost_invalid (hg : g ∉ P.missing x)
    (ht : t ∈ lost (Row.convert P x d i) x g i) :
    ¬ Test P x w t ∅ ∅ g d i S := by
  intro test
  obtain ⟨tx,l,m⟩ := (mem_filter.mp ht).2
  rcases test.run with ⟨u,_⟩|⟨_,u,_⟩|⟨_,_,_,_,_,_,_,ok,_⟩
  · simp at u
  · exact hg u
  · rw [sweep_miss,if_neg (not_not.mpr l)] at ok
    exact exclusive tx l m ok

theorem BlockedList.lost_early (h : BlockedList P x A g d U B) (ht : t ∈ U)
    (hg : g ∉ P.missing x) (hd : d ∈ P.missing x)
    (lostT : t ∈ lost P x g d) (j : Fin D) : t ∈ bad P x g d d {d,j} := by
  obtain ⟨tx,m,w,_,_,_,e,_⟩ := h t ht
  refine mem_filter.mpr ⟨mem_univ _,tx,m,w,∅,∅,e,by simp,by simp,by simp,?_⟩
  apply lost_invalid hg
  simpa only [Row.convert,if_pos hd] using lostT

theorem BlockedList.outside_early (h : BlockedList P x A g d U B) (ht : t ∈ U)
    (hg : g ∉ P.missing x) (hd : d ∉ P.missing x)
    (lostT : t ∈ early P x g d i) (j : Fin D) : t ∈ bad P x g d i {i,j} := by
  obtain ⟨tx,m,w,_,_,_,e,_⟩ := h t ht
  refine mem_filter.mpr ⟨mem_univ _,tx,m,w,∅,∅,e,by simp,by simp,by simp,?_⟩
  rcases mem_union.mp lostT with u|u
  · intro test
    have ok := test.first.ok
    have l := (record_spec (mem_filter.mp u).2).2.1
    rw [Row.convert,if_neg hd,sweep_miss,if_neg (not_not.mpr l)] at ok
    exact exclusive tx l ok m
  · apply lost_invalid hg
    simpa only [Row.convert,if_neg hd] using u

end
end V6.DCount.Direct
