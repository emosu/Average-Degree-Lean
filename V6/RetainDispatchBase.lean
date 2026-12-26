import V6.RetainUnpaid
import V6.InitialEvents
import V6.FDirectBase

/-! Section 5. Index all four table rows by the color l on the output
edge and the color m missed at the output terminal. This fixes the
preparation permutation before any change of variables. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Initial
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {x y z w t : V}
  {F Q T : Finset (Fin D)} {a e β g d l m : Fin D}

def first (P : Color V D) (x : V) (g l m : Fin D) := if g ∈ P.missing x then m else l

def post (P : Color V D) (x : V) (g d l m : Fin D) :=
  if g ∈ P.missing x then Row.convert P x d m else finish P x d l g m

def choices (P : Color V D) (x : V) (F : Finset (Fin D)) (a e : Fin D) :=
  P.missing x \ protectedSet F a e

structure Draw (P : Color V D) (x : V) (F : Finset (Fin D)) (a e g d l m : Fin D) : Prop where
  one : l ∈ choices P x F a e
  two : m ∈ choices P x F a e
  ne : m ≠ l
  left : g ∈ P.missing x → l = g
  right : d ∈ P.missing x → first P x g l m = d

structure Follow (P : Color V D) (x y z w t : V) (F : Finset (Fin D))
    (a e g d β : Fin D) (Q : Finset (Fin D)) : Prop where
  base : Base P x y z w a e β F
  terminal : Terminal P x y z w t F g
  sel : Selected P x y z w a e β F Q
  kept : g ∈ retained P x y z w a e β F
  free : g ∉ Q
  test : d ∈ unpaid P t F Q a e β

/-- A post-table loss at the original z and t. For fixed labels and a
terminal the two original edges determine w and then z. -/
def late (P : Color V D) (x z t : V) (e g d l m : Fin D) : Prop :=
  t ≠ x ∧ ∃ β ∈ P.outside x e, β ≠ g ∧ β ≠ d ∧
    ∃ w, P.edge z w β ∧ P.edge w t g ∧ UnpaidLoss (post P x g d l m) x z w t β l m

theorem split_event (ev : Event P x y z w t F a e g d) :
    (∃ T, Blocked P x w t F a e g d T) ∨ ∃ β Q, Follow P x y z w t F a e g d β Q := by
  rcases ev.reason with h|⟨b,U,r,t₀,s,hg,ng,hd⟩
  · exact .inl h
  · exact .inr ⟨b,U,r,t₀,s,hg,ng,hd⟩

theorem Follow.fresh (h : Follow P x y z w t F a e g d β Q)
    (dr : Draw P x F a e g d l m)
    (ok : g ∈ P.missing x → d ∉ P.missing x → m ∉ Q) :
    l ∉ restrictions F Q a e β ∧ m ∉ restrictions F Q a e β := by
  by_cases ga : g ∈ P.missing x
  · refine ⟨(dr.left ga).symm ▸ h.sel.fresh_g h.base h.terminal h.kept h.free,?_⟩
    by_cases da : d ∈ P.missing x
    · have eq : m = d := by simpa only [first, if_pos ga] using dr.right da
      rw [eq]
      exact (mem_unpaid.mp h.test).2
    · obtain ⟨ma,mf⟩ := mem_sdiff.mp dr.two
      exact fun p => (mem_insert.mp p).elim
        (fun eq => (h.sel.beta_out h.kept h.free).2 (eq ▸ ma))
        (fun q => (mem_union.mp q).elim mf (ok ga da))
  · obtain ⟨la,lf⟩ := mem_sdiff.mp dr.one
    obtain ⟨ma,mf⟩ := mem_sdiff.mp dr.two
    exact ⟨h.sel.fresh_out h.kept h.free ga la lf,h.sel.fresh_out h.kept h.free ga ma mf⟩

theorem Follow.late_of_test (h : Follow P x y z w t F a e g d β Q)
    (dr : Draw P x F a e g d l m)
    (test : Test P x w t (restrictions F Q a e β) {a,e} g d (first P x g l m) {l,m}) :
    late P x z t e g d l m := by
  have ⟨be,bo⟩ := h.sel.beta_out h.kept h.free
  have bout : β ∈ P.outside x e := mem_filter.mpr
    ⟨mem_univ _,mt mem_missing.mpr bo,be⟩
  have bd : β ≠ d := fun eq => (mem_unpaid.mp h.test).2 (mem_insert.mpr (.inl eq.symm))
  refine ⟨h.terminal.xt.symm,β,bout,(h.terminal.ne_beta h.base).symm,bd,
    w,h.base.zw,h.terminal.edge,?_⟩
  rcases h.sel.loss_test h.base h.terminal h.kept h.free test with
    ⟨ga,_,loss⟩|⟨go,j,_,_,ji,eq,loss⟩
  · rw [post,if_pos ga]
    simp only [first,if_pos ga] at loss
    exact (dr.left ga).symm ▸ loss
  · rw [post,if_neg go]
    simp only [first,if_neg go] at eq loss ji
    have q : j ∈ ({l,m} : Finset (Fin D)) := by rw [eq]; simp
    have jm : j = m := mem_singleton.mp ((mem_insert.mp q).resolve_left ji)
    exact jm ▸ loss

variable [Fintype V]

theorem Follow.dispatch (h : Follow P x y z w t F a e g d β Q)
    (dr : Draw P x F a e g d l m)
    (ok : g ∈ P.missing x → d ∉ P.missing x → m ∉ Q) :
    t ∈ Direct.bad P x g d (first P x g l m) {l,m} ∨ late P x z t e g d l m := by
  let H := restrictions F Q a e β
  by_cases test : Test P x w t H {a,e} g d (first P x g l m) {l,m}
  · exact .inr (h.late_of_test dr test)
  obtain ⟨lf,mf⟩ := h.fresh dr ok
  obtain ⟨md,df⟩ := mem_unpaid.mp h.test
  exact .inl (mem_filter.mpr ⟨mem_univ _,h.terminal.xt.symm,md,w,H,{a,e},h.terminal.edge,
    h.sel.fresh_g h.base h.terminal h.kept h.free,df,
    disjoint_insert_left.mpr ⟨lf,disjoint_singleton_left.mpr mf⟩,test⟩)

theorem blocked_dispatch (ev : Event P x y z w t F a e g d)
    (b : Blocked P x w t F a e g d T) (dr : Draw P x F a e g d l m)
    (dis : Disjoint ({l,m} : Finset (Fin D)) T) :
    t ∈ Direct.bad P x g d (first P x g l m) {l,m} := by
  exact mem_filter.mpr ⟨mem_univ _,ev.tx,ev.md,w,protectedSet F a e,{a,e},ev.wt,ev.gf,ev.df,
    disjoint_insert_left.mpr ⟨(mem_sdiff.mp dr.one).2,
      disjoint_singleton_left.mpr (mem_sdiff.mp dr.two).2⟩,fun test => b.hit _ _ test dis⟩

end
end V6.DCount.Dispatch