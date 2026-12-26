import V6.FailDrawRestore
import V6.FailCoverClean

/-! Selected paths that can be tested with protected colors. The two
kinds of test are disjoint already at the level of walks. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial FailDraw
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {L : V → ℝ} {α ε : ℝ}
  {R : Finset (Fin D)} {p : V × V}
namespace Data
variable (q : Data G P x y e false R l)


def extraLabels (ε : ℝ) (z w t : V) : Finset (Fin D) :=
  if edgeLabel P z w e ∉ q.omitSet z ∧ ε*D ≤ (G.p D t:ℝ) then
    P.missing t \ insert (edgeLabel P z w e) (q.omitSet z)
  else ∅

def extraTests (ε : ℝ) (d : Fin D) (t : V) : Finset (V × V) :=
  univ.filter fun p => p.1 ∈ q.S ∧ (p.2,t) ∈ q.paths p.1 ∧ d ∈ q.extraLabels ε p.1 p.2 t

def fullTests (ε : ℝ) (d : Fin D) (t : V) : Finset (V × V) :=
  q.preTests d t ∪ q.extraTests ε d t

theorem extra_info (m : p ∈ q.extraTests ε d t) :
    p.1 ∈ q.S ∧ (p.2,t) ∈ q.paths p.1 ∧ edgeLabel P p.1 p.2 e ∉ q.omitSet p.1 ∧
    ε*D ≤ (G.p D t:ℝ) ∧ P.miss t d ∧ d ∉ q.omitSet p.1 ∧ d ≠ edgeLabel P p.1 p.2 e := by
  obtain ⟨_,hz,path,u⟩ := mem_filter.mp m
  unfold extraLabels at u
  split at u
  · next h =>
      obtain ⟨hm,nn⟩ := mem_sdiff.mp u
      simp only [mem_insert,not_or] at nn
      exact ⟨hz,path,h.1,h.2,mem_missing.mp hm,nn.2,nn.1⟩
  contradiction

theorem extra_disjoint (ε : ℝ) (d : Fin D) (t : V) :
    Disjoint (q.preTests d t) (q.extraTests ε d t) := by
  refine disjoint_left.mpr fun p pre ext => ?_
  exact (q.mem_pre.mp pre).2 (q.path_info (q.extra_info ext).2.1).2.1

theorem full_within (ε : ℝ) : FailWalk.within G q.S (q.fullTests ε) := by
  intro d t p m
  rcases mem_union.mp m with pre|ext
  · exact q.within_pre d t p pre
  obtain ⟨hz,path,_⟩ := q.extra_info ext
  obtain ⟨zw,_,wt,_⟩ := q.path_info path
  exact ⟨hz,mem_N.mp zw,mem_N.mp wt⟩

theorem full_eligible (ε : ℝ) :
    ∀ d t, ∀ p ∈ q.fullTests ε d t, FailDraw.Eligible P x y e l q.W d t p := by
  intro d t p m
  rcases mem_union.mp m with pre|ext
  · exact .inl (q.unbounded_pre d t p pre)
  obtain ⟨hz,path,bf,_,mt,df,db⟩ := q.extra_info ext
  obtain ⟨s,term,_⟩ := q.active_path path
  exact .inr ⟨_,_,_,q.edge hz,s.zw,term,mt,bf,df,db,q.fail.size _ (q.sub hz)⟩

theorem full_heavy (ε : ℝ) :
    ∀ d t, ∀ p ∈ q.fullTests ε d t, FailDraw.Allowed P x y e l d t p ∨
      ⌈ε*D⌉₊ ≤ (P.missing t).card := by
  intro d t p m
  rcases mem_union.mp m with pre|ext
  · exact .inl (q.unbounded_pre d t p pre)
  have u := (q.extra_info ext).2.2.2.1
  exact .inr ((Nat.ceil_le.mpr u).trans (Joint.deficit q.frame t))

theorem full_wt (ε : ℝ) :
    ∀ d t, ∀ p ∈ q.fullTests ε d t, ∀ a, P.edge y p.1 a →
      P.witness x y p.1 a e false (P.missing x) R (l+1) (q.W p.1) :=
  fun d t p hp => q.wit _ (q.sub (q.full_within ε d t p hp).1)

theorem unpaid_path (ε : ℝ) : ∀ d t, ∀ p ∈ unpaid P x y e l (q.fullTests ε) d t,
    p.1 ∈ q.S ∧ (p.2,t) ∈ q.paths p.1 := by
  intro d t p m
  obtain ⟨h,n⟩ := mem_filter.mp m
  obtain ⟨hz,path,_⟩ := q.extra_info ((mem_union.mp h).resolve_left
    (fun pre => n (q.unbounded_pre d t p pre)))
  exact ⟨hz,path⟩

theorem count_full (ε : ℝ) :
    FailWalk.testCount (q.fullTests ε) =
    FailWalk.testCount q.preTests + FailWalk.testCount (q.extraTests ε) := by
  unfold FailWalk.testCount fullTests
  simp_rw [card_union_of_disjoint (q.extra_disjoint ε _ _),Nat.cast_add,sum_add_distrib]

end Data
end
end V6.FailCover
