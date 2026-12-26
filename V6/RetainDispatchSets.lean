import V6.RetainDispatchBase
import V6.FDirectEscapeBase

/-! The partition into tests billed to the nonflexible list and tests on
the unpaid retained edges is disjoint even if the witnesses overlap. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Initial
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y z w t : V}
  {F Q T A : Finset (Fin D)} {a e β g d l m : Fin D}

def targets (P : Color V D) (x y z : V) (F : Finset (Fin D)) (a e g d : Fin D) :=
  univ.filter fun t => 12 ≤ (P.missing t).card ∧ ∃ w, Event P x y z w t F a e g d

def held (P : Color V D) (x y z : V) (F : Finset (Fin D)) (a e g d : Fin D) :=
  univ.filter fun t => 12 ≤ (P.missing t).card ∧ ∃ w β Q, Follow P x y z w t F a e g d β Q

def lateSet (P : Color V D) (x z : V) (e g d l m : Fin D) :=
  univ.filter fun t => late P x z t e g d l m

theorem mem_targets : t ∈ targets P x y z F a e g d ↔
    (t,g,d) ∈ Initial.triples P x y z F a e := by simp [targets,Initial.triples]

theorem held_sub : held P x y z F a e g d ⊆ targets P x y z F a e g d := by
  intro t ht
  obtain ⟨cap,w,β,Q,h⟩ := (mem_filter.mp ht).2
  obtain ⟨md,df⟩ := mem_unpaid.mp h.test
  have gf := h.sel.fresh_g h.base h.terminal h.kept h.free
  simp only [restrictions,mem_insert,mem_union,not_or] at gf df
  exact mem_filter.mpr ⟨mem_univ _,cap,w,h.terminal.xt.symm,h.terminal.edge,md,gf.2.1,df.2.1,
    .inr ⟨β,Q,h.base,h.terminal,h.sel,h.kept,h.free,h.test⟩⟩

theorem residual_blocked (P : Color V D) (x y z : V) (F : Finset (Fin D))
    (a e g d : Fin D) :
    ∃ B, Direct.BlockedList P x (choices P x F a e) g d
      (targets P x y z F a e g d \ held P x y z F a e g d) B := by
  let U := targets P x y z F a e g d \ held P x y z F a e g d
  have find (t) (ht : t ∈ U) :
      ∃ T w, Event P x y z w t F a e g d ∧ Blocked P x w t F a e g d T := by
    obtain ⟨ev,nh⟩ := mem_sdiff.mp ht
    obtain ⟨cap,w,ew⟩ := (mem_filter.mp ev).2
    rcases split_event ew with ⟨T,b⟩|⟨β,Q,h⟩
    · exact ⟨T,w,ew,b⟩
    · exact (nh (mem_filter.mpr ⟨mem_univ _,cap,w,β,Q,h⟩)).elim
  let B (t : V) := if h : t ∈ U then (find t h).choose else ∅
  refine ⟨B,?_⟩
  intro t ht
  obtain ⟨w,ev,b⟩ := (find t ht).choose_spec
  refine ⟨ev.tx,ev.md,w,F,a,e,ev.wt,ev.gf,ev.df,
    disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2,?_⟩
  unfold B
  rw [dif_pos ht]
  exact b

theorem target_count (P : Color V D) (x y z : V) (F : Finset (Fin D)) (a e g d : Fin D) :
    (targets P x y z F a e g d \ held P x y z F a e g d).card +
      (held P x y z F a e g d).card = (targets P x y z F a e g d).card :=
  card_sdiff_add_card_eq_card held_sub

theorem bad_split (P : Color V D) (x y z : V) (F : Finset (Fin D)) (a e g d : Fin D)
    (U : Finset V) :
    ((targets P x y z F a e g d \ held P x y z F a e g d) ∩ U).card +
      (held P x y z F a e g d ∩ U).card ≤ U.card := by
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset inter_subset_right inter_subset_right)
  · exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp (mem_inter.mp h).1).2 (mem_inter.mp k).1

theorem labels_ne (ht : t ∈ targets P x y z F a e g d) : g ≠ d := by
  obtain ⟨_,w,h⟩ := (mem_filter.mp ht).2
  rintro rfl
  exact h.md ⟨_,P.symm h.wt⟩

theorem to_late (ht : t ∈ held P x y z F a e g d)
    (dr : Draw P x F a e g d l m) (nmix : g ∉ P.missing x ∨ d ∈ P.missing x) :
    t ∈ Direct.bad P x g d (first P x g l m) {l,m} ∨ t ∈ lateSet P x z e g d l m := by
  obtain ⟨_,w,β,Q,h⟩ := (mem_filter.mp ht).2
  exact (h.dispatch dr fun ga do' => (nmix.elim (fun n => n ga) do').elim).imp_right
    fun u => mem_filter.mpr ⟨mem_univ _,u⟩

theorem both_inside (ga : g ∈ choices P x F a e) (da : d ∈ choices P x F a e) :
    held P x y z F a e g d ⊆ lateSet P x z e g d g d := by
  intro t ht
  have gx := (mem_sdiff.mp ga).1
  have dx := (mem_sdiff.mp da).1
  have ne := labels_ne (held_sub ht)
  have dr : Draw P x F a e g d g d := ⟨ga,da,ne.symm,fun _ => rfl,by simp [first,gx]⟩
  refine (to_late ht dr (.inr dx)).resolve_left ?_
  simp [first,gx,Direct.inside gx dx]

theorem outside_inside (go : g ∉ P.missing x) (da : d ∈ choices P x F a e)
    (hm : m ∈ (choices P x F a e).erase d) :
    held P x y z F a e g d ⊆ Direct.bad P x g d d {d,m} ∪ lateSet P x z e g d d m := by
  intro t ht
  obtain ⟨ne,ma⟩ := mem_erase.mp hm
  have dr : Draw P x F a e g d d m :=
    ⟨da,ma,ne,fun h => (go h).elim,by simp [first,go]⟩
  simpa only [first,if_neg go,mem_union] using to_late ht dr (.inl go)

theorem both_outside (go : g ∉ P.missing x) (do' : d ∉ P.missing x)
    (la : l ∈ choices P x F a e) (hm : m ∈ (choices P x F a e).erase l) :
    held P x y z F a e g d ⊆ Direct.bad P x g d l {l,m} ∪ lateSet P x z e g d l m := by
  intro t ht
  obtain ⟨ne,ma⟩ := mem_erase.mp hm
  have dr : Draw P x F a e g d l m :=
    ⟨la,ma,ne,fun h => (go h).elim,fun h => (do' h).elim⟩
  simpa only [first,if_neg go,mem_union] using to_late ht dr (.inl go)

theorem inside_outside (ga : g ∈ choices P x F a e) (do' : d ∉ P.missing x)
    (ht : t ∈ held P x y z F a e g d) :
    ∃ Q : Finset (Fin D), Q.card ≤ 2 ∧ ∀ m ∈ (choices P x F a e).erase g, m ∉ Q →
      t ∈ Direct.bad P x g d m {g,m} ∨ t ∈ lateSet P x z e g d g m := by
  obtain ⟨_,w,β,Q,h⟩ := (mem_filter.mp ht).2
  refine ⟨Q,h.sel.size,?_⟩
  intro m hm nq
  obtain ⟨ne,ma⟩ := mem_erase.mp hm
  have gx := (mem_sdiff.mp ga).1
  have dr : Draw P x F a e g d g m := ⟨ga,ma,ne,fun _ => rfl,fun h => (do' h).elim⟩
  simpa only [first,if_pos gx] using (h.dispatch dr fun _ _ => nq).imp_right
    fun u => (show t ∈ lateSet P x z e g d g m from mem_filter.mpr ⟨mem_univ _,u⟩)

end
end V6.DCount.Dispatch