import V6.ForcedMove
import V6.ForcedMean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace V6.Color
open Row Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P Q R : Color V D} {x y w z v u : V}
    {a b i j η ξ : Fin D} {K F I : Finset (Fin D)}

variable {A Z' : Finset (Fin D)} {fixed : Bool} {W : V → Finset (Fin D)} {Z : Finset V}

/-- A failure together with the witness selected in Section 6. The
only moves tested by this predicate use at most four colors in all,
so it also covers every level of the manuscript's wider search. -/
structure Fails (P : Color V D) (x y : V) (η : Fin D) (fixed : Bool)
    (A I : Finset (Fin D)) (Z : Finset V) (W : V → Finset (Fin D)) : Prop where
  blank : P.Blank x y
  inside : A = P.missing x
  subset : I ⊆ A
  all : fixed = false → I = A
  eta : P.miss y η
  size : ∀ z ∈ Z, (W z).card ≤ 1
  atZ : ∀ z ∈ Z, ∃ a, P.edge y z a ∧ a ∉ W z ∧ η ∉ W z ∧
    (P.miss x a → W z = ∅ ∧ fixed = false) ∧
    (∀ v, P.edge x v a → ¬ P.Tiny x y v ((A \ I) ∪ W z)) ∧
    (fixed = true → ∀ ξ ∈ W z, ξ ∉ A ∧
      (P.miss z ξ → ∀ i ∈ I, P.record x i ξ = some z))

def forcedAt (P : Color V D) (fixed : Bool) (A : Finset (Fin D))
    (W : V → Finset (Fin D)) (z : V) :=
  P.missing z \ (if fixed then A else W z)

def exc (P : Color V D) (x _y z : V) (a : Fin D) (W : V → Finset (Fin D)) :=
  if P.miss x a then ({a} : Finset (Fin D)) else W z

variable [Fintype V]

theorem Fails.endpoints (h : Fails P x y η fixed A I Z W) (hz : z ∈ Z)
    (hc : ξ ∈ P.forcedAt fixed A W z) :
    ξ ∉ A ∧ ∃ E : Finset (Fin D), E.card ≤ (if fixed then 0 else 1) ∧
      ∀ i ∈ I, i ∉ E → P.record x i ξ = some z := by
  obtain ⟨a,e,na,ne,mark,fail,req⟩ := h.atZ z hz
  have eq (i) : i ∈ A ↔ P.miss x i := by rw [h.inside,mem_missing]
  obtain ⟨hm,hc⟩ := mem_sdiff.mp hc
  have m := mem_missing.mp hm
  by_cases hw : ξ ∈ W z
  · have fix : fixed = true := by
      cases fixed
      · exact (hc hw).elim
      · rfl
    obtain ⟨a₁,a₂⟩ := req fix ξ hw
    exact ⟨a₁,∅,by simp,fun i hi _ => a₂ m i hi⟩
  let F := (A \ I) ∪ W z
  have nn : η ∉ F := by
    intro he
    have hf := (mem_union.mp he).resolve_right ne
    exact h.blank.block.disj h.blank.ne h.blank.empty ((eq _).mp (mem_sdiff.mp hf).1) h.eta
  have fr : P.miss x a ∨ ¬ P.Free x z a η F := by
    by_cases hma : P.miss x a
    · exact .inl hma
    obtain ⟨v,hv⟩ := not_not.mp hma
    have an : a ∉ F := fun ha => hma ((eq _).mp
      (mem_sdiff.mp ((mem_union.mp ha).resolve_right na)).1)
    exact .inr fun g => fail v hv (free_move h.blank e hv h.eta an nn g)
  have no : ξ ∉ F := by
    intro hf
    have hj := mem_sdiff.mp ((mem_union.mp hf).resolve_right hw)
    cases hf' : fixed
    · exact hj.2 (by rw [h.all hf']; exact hj.1)
    · simp [hf',hj.1] at hc
  obtain ⟨ho,hall⟩ := (failure h.blank e h.eta nn fr).2 ξ m no
  refine ⟨fun hi => (mem_filter.mp ho).2.1 ((eq _).mp hi),?_⟩
  by_cases fix : fixed = true
  · refine ⟨∅,by simp,?_⟩
    intro i hi _
    have hm' := (eq _).mp (h.subset hi)
    have nw : i ∉ W z := fun g => (req fix _ g).1 (h.subset hi)
    have ia : i ≠ a := by rintro rfl; exact Bool.noConfusion (fix.symm.trans (mark hm').2)
    exact hall _ hm' (by simp [F,hi,nw]) ia
  refine ⟨P.exc x y z a W,?_,?_⟩
  · by_cases ha : P.miss x a <;> simp [exc,ha,fix,h.size z hz]
  intro i hi hfi
  have hm' := (eq _).mp (h.subset hi)
  by_cases ma : P.miss x a
  · simp only [exc,if_pos ma,mem_singleton] at hfi
    exact hall i hm' (by simp [F,hi,(mark ma).1]) hfi
  · simp only [exc,if_neg ma] at hfi
    exact hall i hm' (by simp [F,hi,hfi]) (fun eq => ma (eq ▸ hm'))

def forcedSet (P : Color V D) (fixed : Bool) (A : Finset (Fin D))
    (Z : Finset V) (W : V → Finset (Fin D)) :=
  Z.biUnion (P.forcedAt fixed A W)

theorem Fails.unique (h : Fails P x y η fixed A I Z W)
    (sz : (if fixed then 0 else 2) < I.card) :
    Set.PairwiseDisjoint (↑Z : Set V) (P.forcedAt fixed A W) := by
  intro z hz w hw nw
  apply disjoint_left.mpr
  intro ξ ez ew
  obtain ⟨_,E,hE,he⟩ := h.endpoints hz ez
  obtain ⟨_,F,hF,hf⟩ := h.endpoints hw ew
  have sub : ¬ I ⊆ E ∪ F := by
    intro s
    have hg := (card_le_card s).trans (card_union_le _ _)
    cases fixed <;> simp only [Bool.false_eq_true, if_false, if_true] at hE hF sz <;> omega
  obtain ⟨i,hi,hq⟩ := not_subset.mp sub
  obtain ⟨a,b⟩ := not_or.mp (mt mem_union.mpr hq)
  exact nw (Option.some.inj ((he _ hi a).symm.trans (hf _ hi b)))

theorem Fails.count (h : Fails P x y η fixed A I Z W)
    (sz : (if fixed then 0 else 2) < I.card) :
    (P.forcedSet fixed A Z W).card = ∑ z ∈ Z, (P.forcedAt fixed A W z).card :=
  card_biUnion (h.unique sz)

end
end V6.Color
