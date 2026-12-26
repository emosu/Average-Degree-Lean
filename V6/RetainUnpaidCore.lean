import V6.RetainDiscard
import V6.LossGraph

/-! Section 5. The opening step on an unpaid edge. Both additional sweeps
use the same inside palette as the successful table preparation. -/
namespace V6.Row.Retain
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P R : Color V D} {x y z w t : V}
  {F I O Q : Finset (Fin D)} {a e β g d l m : Fin D}

/-- l is the new edge color and m the missing color. The two requests
are made in order, counting only the first loss. -/
def UnpaidLoss (R : Color V D) (x z w t : V) (β l m : Fin D) : Prop :=
  R.edge z w β ∧ R.edge w t l ∧ R.miss t m ∧
    (¬ (R.sweep x m β).miss t β ∨
      ((R.sweep x m β).miss t β ∧ ¬ ((R.sweep x m β).sweep x l β).miss t l))

def restrictions (F Q : Finset (Fin D)) (a e β : Fin D) := insert β (protectedSet F a e ∪ Q)

theorem mem_unpaid : d ∈ unpaid P t F Q a e β ↔ P.miss t d ∧ d ∉ restrictions F Q a e β := by
  simp only [unpaid,mem_sdiff,mem_missing,restrictions]

theorem Selected.fresh_g (s : Selected P x y z w a e β F Q)
    (r : Base P x y z w a e β F) (t₀ : Terminal P x y z w t F g)
    (hg : g ∈ retained P x y z w a e β F) (ng : g ∉ Q) :
    g ∉ restrictions F Q a e β := by
  obtain ⟨ga,ge⟩ := s.ordinary _ hg ng
  simp [restrictions,protectedSet,ng,ga,ge,t₀.free,t₀.ne_beta r]

theorem Selected.beta_out (s : Selected P x y z w a e β F Q)
    (hg : g ∈ retained P x y z w a e β F) (ng : g ∉ Q) :
    β ≠ e ∧ β ∉ P.missing x := by
  have h := s.outside hg ng
  simpa only [Ready,mem_insert,not_or] using h

private theorem no_opening (s : Selected P x y z w a e β F Q)
    (r : Base P x y z w a e β F) (hg : g ∈ retained P x y z w a e β F) (ng : g ∉ Q)
    (inA : I ⊆ P.missing x) (ic : I.card ≤ 2) (out : Disjoint O (P.missing x))
    (oc : O.card ≤ 3) (avoid : Disjoint (I ∪ O) (protectedSet F a e ∪ Q))
    (off : Off P R x (I ∪ O)) (l : Fin D) (hl : l ∈ I) : ¬ R.edge z w l := by
  intro hit
  simp only [protectedSet,disjoint_union_right,disjoint_insert_right] at avoid
  have avoidF := disjoint_union_left.mp avoid.1.2.2
  exact s.blocked _ hg ng R I O
    (r.admit ⟨off,inA,out,avoidF.1,avoidF.2,ic,oc⟩ avoid.1.2.1 avoid.1.1
      ⟨l,mem_insert_of_mem hl,hit⟩) avoid.2.symm

/-- Apply the two sweeps of Lemma 3.2(i). Avoiding an opening forces the
second protected path through w and t, so a first survivor necessarily
fails the second request. -/
private theorem sweep_loss (s : Selected P x y z w a e β F Q)
    (r : Base P x y z w a e β F) (hg : g ∈ retained P x y z w a e β F) (ng : g ∉ Q)
    (inA : I ⊆ P.missing x) (ic : I.card ≤ 2) (out : Disjoint O (P.missing x))
    (oc : O.card ≤ 3) (avoid : Disjoint (I ∪ O) (protectedSet F a e ∪ Q))
    (off : Off P R x (I ∪ O)) (tx : t ≠ x)
    (hl : l ∈ I) (hm : m ∈ I) (hb : β ∈ O) (lm : l ≠ m)
    (zw : R.edge z w β) (wt : R.edge w t l) (mt : R.miss t m) :
    UnpaidLoss R x z w t β l m := by
  let X := R.sweep x m β
  have lb : l ≠ β := by
    rintro rfl
    exact disjoint_left.mp out hb (inA hl)
  have first : Off P X x (I ∪ O) := by
    simpa only [union_idempotent,X] using
      off.join (Off.sweep R x (mem_union_left O hm) (mem_union_right I hb))
  have second : Off P (X.sweep x l β) x (I ∪ O) := by
    simpa only [union_idempotent] using
      first.join (Off.sweep X x (mem_union_left O hl) (mem_union_right I hb))
  have mx : R.link m β x z := by
    by_contra no
    apply no_opening s r hg ng inA ic out oc avoid first m hm
    simpa only [X,sweep_edge,if_pos no,Equiv.swap_apply_left] using zw
  have zw' : X.edge z w β := by
    simpa only [X,sweep_edge,if_neg (not_not.mpr mx)] using zw
  have lx : X.link l β x z := by
    by_contra no
    apply no_opening s r hg ng inA ic out oc avoid second l hl
    simpa only [sweep_edge,if_pos no,Equiv.swap_apply_left] using zw'
  have wt' : X.edge w t l := (sweep_fixed lm lb).mpr wt
  have link : X.link l β x t := (lx.tail (.inr zw')).tail (.inl wt')
  refine ⟨zw,wt,mt,?_⟩
  by_cases survives : X.miss t β
  · refine .inr ⟨survives,?_⟩
    change ¬ (X.sweep x l β).miss t l
    rw [sweep_miss,if_neg (not_not.mpr link)]
    exact fun miss => exclusive tx link miss survives
  · exact .inl survives

/-- The only possible outside colors in the complete run are β, g, d.
Either inside label among g and d is already in the pair {l,m}. -/
theorem Selected.post_loss (s : Selected P x y z w a e β F Q)
    (r : Base P x y z w a e β F) (t₀ : Terminal P x y z w t F g)
    (hg : g ∈ retained P x y z w a e β F) (ng : g ∉ Q)
    (df : d ∉ restrictions F Q a e β)
    (lf : l ∉ restrictions F Q a e β) (mf : m ∉ restrictions F Q a e β)
    (la : l ∈ P.missing x) (ma : m ∈ P.missing x) (lm : l ≠ m)
    (gin : g ∈ P.missing x → g ∈ ({l,m} : Finset (Fin D)))
    (din : d ∈ P.missing x → d ∈ ({l,m} : Finset (Fin D)))
    (off : Off P R x {g,d,l,m}) (wt : R.edge w t l) (mt : R.miss t m) :
    UnpaidLoss R x z w t β l m := by
  let I : Finset (Fin D) := {l,m}
  let O := ({β,g,d} : Finset (Fin D)) \ P.missing x
  have gf := s.fresh_g r t₀ hg ng
  simp only [restrictions,mem_insert,not_or] at gf df lf mf
  have zw := (off.keep z w β (by simp [Ne.symm gf.1,Ne.symm df.1,Ne.symm lf.1,
    Ne.symm mf.1])).mpr r.zw
  have sub : ({g,d,l,m} : Finset (Fin D)) ⊆ I ∪ O := by
    apply insert_subset_iff.mpr
    refine ⟨?_,insert_subset_iff.mpr ⟨?_,subset_union_left⟩⟩
    · by_cases ga : g ∈ P.missing x
      · exact mem_union_left _ (gin ga)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨by simp,ga⟩)
    · by_cases da : d ∈ P.missing x
      · exact mem_union_left _ (din da)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨by simp,da⟩)
  obtain ⟨be,bo⟩ := s.beta_out hg ng
  have bf : β ∉ protectedSet F a e ∪ Q := by
    simp [protectedSet,be,r.ba,r.free,s.beta r]
  have avoid : Disjoint (I ∪ O) (protectedSet F a e ∪ Q) := by
    apply disjoint_union_left.mpr
    refine ⟨?_,Disjoint.mono_left (sdiff_subset (s := ({β,g,d} : Finset (Fin D)))) ?_⟩
    · simp only [I,disjoint_insert_left,disjoint_singleton_left]
      exact ⟨lf.2,mf.2⟩
    · simp only [disjoint_insert_left,disjoint_singleton_left]
      exact ⟨bf,gf.2,df.2⟩
  exact sweep_loss s r hg ng (by simp [I,insert_subset_iff,la,ma]) card_le_two
    (disjoint_left.mpr fun _ ho => (mem_sdiff.mp ho).2)
    ((card_le_card sdiff_subset).trans card_le_three) avoid (off.expand sub) t₀.xt.symm
    (by simp [I]) (by simp [I]) (by simp [O,bo]) lm zw wt mt

end
end V6.Row.Retain