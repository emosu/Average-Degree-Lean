import V6.JointWitness
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}
variable {δ : Fin D} {C H : Finset (Fin D)} {l n r b N : ℕ}
variable {X : Finset V} {h M : ℕ}

def firstError (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) : ℝ :=
  if fixed then fixedOmissions G P x y e I l + (nonAbs G P x y e I l).card
  else (etaMissing G P x y e l).card

def atCost (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) :=
  ∑ v ∈ primed G P x y e fixed I l, (G.p D v:ℝ)

theorem deficit (f : Frame G P x y) (v : V) : G.p D v ≤ (P.missing v).card := by
  rw [missing_card,Graph.p,Graph.deg]
  apply Nat.sub_le_sub_left
  apply card_le_card
  exact fun t ht => mem_N.mpr ((f.E v t).mp (.inl (mem_filter.mp ht).2))

theorem regular_exclusion (_h : G.Critical D) (f : Frame G P x y)
    (a : Room P x I R fixed l b r n)
    (sup : ∀ c ∈ C, Supply P x y c R fixed j n r) (adj : P.adj x v)
    (mc : P.miss v c) (out : c ∉ P.missing x) (reg : regular P x y v fixed I l c) :
    c ∈ regularAbs P x y v fixed I l C := by
  have nc : c ∉ C := by
    intro cc
    obtain ⟨K,m,k⟩ := reg
    exact no_supply f.B adj a m k (sup c cc) mc
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_missing.mpr mc,
    fun h => (mem_union.mp h).elim out nc⟩,reg⟩

theorem regular_bound (h : G.Critical D) (f : Frame G P x y)
    (a : Room P x I R fixed l b r n)
    (sup : ∀ c ∈ C, Supply P x y c R fixed j n r) (e : Fin D) :
    (∑ v ∈ primed G P x y e fixed I l, ((regularAbs P x y v fixed I l C).card:ℝ)) +
      C.card ≤ (G.deg x:ℝ) := by
  have dis : Disjoint C (P.missing x) := disjoint_left.mpr fun _ hc => (sup _ hc).out
  have hr : R = reserve (P.missing x) I fixed := by
    cases fixed
    · exact (a.large rfl).1
    · exact (a.fixed_size rfl).1
  obtain ⟨pos,cap⟩ := valid_rooms a
  rw [hr] at pos
  have cnt := first_count (e := e) h f pos cap C dis
  exact_mod_cast Nat.le_of_succ_le cnt

theorem first_unbounded (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (a : Room P x (P.missing x) R false l b r n)
    (sup : ∀ c ∈ C, Supply P x y c R false j n r) :
    atCost G P x y e false (P.missing x) l + C.card ≤
      (G.deg x:ℝ) + firstError G P x y e false (P.missing x) l := by
  let X := primed G P x y e false (P.missing x) l
  let U (v : V) := regularAbs P x y v false (P.missing x) l C
  have per (v) (hv : v ∈ X) : (G.p D v:ℝ) ≤ (U v).card + (if P.miss v e then 1 else 0 : ℝ) := by
    have sub : P.missing v ⊆ U v ∪ (({e} : Finset (Fin D)).filter (P.miss v)) := by
      intro c hc
      have mc := mem_missing.mp hc
      by_cases ce : c = e
      · subst c; exact mem_union_right _ (mem_filter.mpr ⟨mem_singleton_self _,mc⟩)
      obtain ⟨g,eg,_⟩ := candidate_iff.mp (mem_filter.mp (mem_filter.mp hv).1).1
      have cg : c ≠ g := fun h => mc ⟨x,h.symm ▸ P.symm eg⟩
      have reg : regular P x y v false (P.missing x) l c := by
        by_contra no
        exact Bool.false_ne_true (nonregular_fixed f.B (mem_filter.mp
          (mem_filter.mp hv).1).1 eg cg ce no).1
      exact mem_union_left _ (regular_exclusion h f a sup (primed_adj hv) mc
        (fun m => mc (present h f he hv (mem_missing.mp m))) reg)
    have card := (deficit f v).trans ((card_le_card sub).trans (card_union_le _ _))
    have one : ({e} : Finset (Fin D)).filter (P.miss v) = if P.miss v e then {e} else ∅ := by
      ext d
      by_cases dm : P.miss v e <;> simp [dm] <;> rintro rfl <;> exact dm
    rw [one] at card
    by_cases m : P.miss v e
    · simp [m] at card ⊢
      exact_mod_cast card
    simp [m] at card ⊢
    exact_mod_cast card
  have t := sum_le_sum per
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at t
  change atCost G P x y e false (P.missing x) l ≤
    (∑ v ∈ X, ((U v).card:ℝ)) + firstError G P x y e false (P.missing x) l at t
  have q : (∑ v ∈ X, ((U v).card:ℝ)) + C.card ≤ (G.deg x:ℝ) := regular_bound h f a sup e
  linarith only [t,q]

end
end V6.Joint
