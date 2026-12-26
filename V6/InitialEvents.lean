import V6.Special
import V6.InitialTest
import V6.InitialSum
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {l : V → ℝ} {B : ℝ}
open Row Row.Retain
variable {β : Fin D} {U : Finset (Fin D)}

/-- A remaining test in the proof of Lemma 4.3. The first case also
covers an initial edge with an empty set of additional bans. -/
structure Event (P : Color V D) (x y z w t : V) (F : Finset (Fin D))
    (a e g d : Fin D) : Prop where
  tx : t ≠ x
  wt : P.edge w t g
  md : P.miss t d
  gf : g ∉ protectedSet F a e
  df : d ∉ protectedSet F a e
  reason : (∃ T, Blocked P x w t F a e g d T) ∨
    ∃ β Q, Base P x y z w a e β F ∧ Terminal P x y z w t F g ∧
      Selected P x y z w a e β F Q ∧ g ∈ retained P x y z w a e β F ∧ g ∉ Q ∧
      d ∈ unpaid P t F Q a e β

def events (P : Color V D) (x y z w t : V) (F : Finset (Fin D)) (a e : Fin D) :=
  univ.filter fun p : Fin D × Fin D => 12 ≤ (P.missing t).card ∧ Event P x y z w t F a e p.1 p.2

def triples (P : Color V D) (x y z : V) (F : Finset (Fin D)) (a e : Fin D) :=
  univ.filter fun p : V × Fin D × Fin D => 12 ≤ (P.missing p.1).card ∧ ∃ w, Event P x y z w p.1 F a e p.2.1 p.2.2

theorem inject_labels (hl : 12 ≤ (P.missing t).card) (L : Finset (Fin D))
    (h : ∀ d ∈ L, Event P x y z w t F a e g d) :
    L.card ≤ (events P x y z w t F a e).card := by
  refine card_le_card_of_injOn (fun d => (g,d)) ?_ ?_
  · exact fun d hd => mem_filter.mpr ⟨mem_univ _,hl,h d hd⟩
  · exact fun _ _ _ _ eq => (Prod.mk.inj eq).2

theorem count_initial (f : Frame G P x y) (he : P.miss y e) (ea : P.edge y z a)
    (r : UniformWitness P x y a e F)
    (hw : w ∈ G.N z) (ht : t ∈ cells G P x y z w a e F)
    (init : w = x ∨ w = y ∨ t = y) :
    G.p D t - 11 ≤ (events P x y z w t F a e).card := by
  by_cases hl : 12 ≤ (P.missing t).card
  case neg =>
    have sub : univ.filter (P.adj t) ⊆ G.N t := fun _ hv =>
      mem_N.mpr ((f.E _ _).mp (.inl (mem_filter.mp hv).2))
    have b : G.p D t ≤ (P.missing t).card := by
      rw [Graph.p,Graph.deg,missing_card]
      exact Nat.sub_le_sub_left (card_le_card sub) _
    omega
  obtain ⟨g,wt,gf,bl⟩ := initial_tests f he ea hw ht init
  refine (show G.p D t - 11 ≤ G.p D t - 4 by omega).trans
    ((initial_count f r t).trans (inject_labels (g := g) hl _ ?_))
  intro d hd
  exact ⟨(mem_filter.mp ht).2.1,wt,mem_missing.mp (mem_sdiff.mp hd).1,
    gf,(mem_sdiff.mp hd).2,.inl ⟨∅,bl d⟩⟩

theorem count_normal (f : Frame G P x y) (r : Base P x y z w a e β F)
    (t₀ : Terminal P x y z w t F g) (s : Selected P x y z w a e β F U)
    (ns : (w,t) ∉ specialEdges P x y z a e F) (ng : g ∉ U) :
    G.p D t - 11 ≤ (events P x y z w t F a e).card := by
  rw [Graph.p,← f.deg,← missing_card_other t₀.xt.symm t₀.yt.symm]
  by_cases hl : 12 ≤ (P.missing t).card
  case neg => omega
  by_cases hg : g ∈ retained P x y z w a e β F
  · obtain ⟨ga,ge⟩ := s.ordinary g hg ng
    have gf : g ∉ protectedSet F a e := by simp [protectedSet,ge,ga,t₀.free]
    have hu := s.unpaid_count r t
    refine (show (P.missing t).card - 11 ≤ (unpaid P t F U a e β).card by omega).trans
      (inject_labels (g := g) hl _ ?_)
    intro d hd
    obtain ⟨md,nd⟩ := mem_sdiff.mp hd
    exact ⟨t₀.xt.symm,t₀.edge,mem_missing.mp md,gf,
      (fun k => nd (mem_insert_of_mem (mem_union_left _ k))),.inr ⟨β,U,r,t₀,s,hg,ng,hd⟩⟩
  have na : ¬ (g = a ∨ g = e) :=
    fun sp => ns (mem_filter.mpr ⟨mem_univ _,β,g,r,t₀,hg,sp⟩)
  have gf : g ∉ protectedSet F a e := by
    rw [not_or] at na
    simp [protectedSet,na.1,na.2,t₀.free]
  obtain ⟨B,I,O,op,_,ni,hb⟩ := t₀.tests r hg
  refine hb.trans (inject_labels (g := g) hl _ ?_)
  intro d hd
  obtain ⟨⟨md,fd⟩,bad⟩ := mem_nonflex.mp hd
  exact ⟨t₀.xt.symm,t₀.edge,md,gf,(fun k => fd (shield_iff.mpr (.inl k))),
    .inl (blocked_of_nonflexible op ni fd bad)⟩

theorem recover (R : Finset V) (C : V → Finset V) :
    (∑ w ∈ R, ∑ t ∈ C w, (events P x y z w t F a e).card) ≤ (triples P x y z F a e).card := by
  let E (w t : V) := events P x y z w t F a e
  have h : (R.sigma (fun w => (C w).sigma (E w))).card ≤ (triples P x y z F a e).card := by
    apply card_le_card_of_injOn (fun p => (p.2.1,p.2.2))
    · rintro ⟨w,t,g,d⟩ hh
      have h₀ := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hh).2).2).2
      exact mem_filter.mpr ⟨mem_univ _,h₀.1,w,h₀.2⟩
    · rintro ⟨w,t,g,d⟩ hh ⟨v,u,c,b⟩ hv eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      have ew := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hh).2).2).2
      have ev := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp hv).2).2).2
      cases P.det (P.symm ew.2.wt) (P.symm ev.2.wt)
      rfl
  simpa only [card_sigma,E] using h


end
end V6.DCount.Initial
