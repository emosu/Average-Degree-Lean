import V6.SpecialGraph
import V6.RetainDiscard

/-! The weight of all discarded special edges at one fixed failure. -/
namespace V6.Row.Retain
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P B : Color V D} {x y z w t : V}
  {F I O C H K : Finset (Fin D)} {a e g d : Fin D} {n : ℕ}

open Graph Graph.Chain
variable {G : Graph V} {j : ℕ} {β : Fin D}

theorem Terminal.special (t₀ : Terminal P x y z w t F g) (r : Base P x y z w a e β F)
    (ng : g ∉ retained P x y z w a e β F) (sp : g = a ∨ g = e) :
    (P.missing t).card - 11 ≤
      (univ.filter fun d => (w,t,d) ∈ specials P x y z a e F).card := by
  obtain ⟨B,I,O,ad,_,_,b⟩ := t₀.tests r ng
  refine b.trans (card_le_card ?_)
  intro d hd
  obtain ⟨⟨md,fd⟩,bad⟩ := mem_nonflex.mp hd
  exact mem_filter.mpr ⟨mem_univ _,mem_specials t₀.xt.symm t₀.edge sp ad md fd bad⟩

def specialEdges (P : Color V D) (x y z : V) (a e : Fin D) (F : Finset (Fin D)) :
    Finset (V × V) :=
  univ.filter fun p => ∃ β g, Base P x y z p.1 a e β F ∧ Terminal P x y z p.1 p.2 F g ∧
    g ∉ retained P x y z p.1 a e β F ∧ (g = a ∨ g = e)

theorem special_weight_le (f : Frame G P x y) (a e : Fin D) (F : Finset (Fin D)) (z : V)
    (b : V → ℝ) (hb : ∀ t, b t ≤ ((G.p D t - 11 : ℕ) : ℝ)) :
    (∑ p ∈ specialEdges P x y z a e F, b p.2) ≤
      ((specials P x y z a e F).card : ℝ) := by
  let S := specialEdges P x y z a e F
  let tests (p : V × V) := univ.filter fun d => (p.1,p.2,d) ∈ specials P x y z a e F
  have step (p) (hp : p ∈ S) : b p.2 ≤ ((tests p).card : ℝ) := by
    obtain ⟨β,g,r,t₀,ng,sp⟩ := (mem_filter.mp hp).2
    apply (hb _).trans
    apply Nat.cast_le.mpr
    rw [Graph.p,← f.deg,← missing_card_other t₀.xt.symm t₀.yt.symm]
    exact t₀.special r ng sp
  have cnt : (S.sigma tests).card ≤ (specials P x y z a e F).card := by
    apply card_le_card_of_injOn (fun s => (s.1.1,s.1.2,s.2))
    · intro s hs
      exact (mem_filter.mp (mem_sigma.mp hs).2).2
    · rintro ⟨⟨w,t⟩,d⟩ _ ⟨⟨u,v⟩,c⟩ _ eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      rfl
  refine (sum_le_sum step).trans ?_
  rw [← Nat.cast_sum,← card_sigma]
  exact Nat.cast_le.mpr cnt

theorem special_weight (f : Frame G P x y) (he : P.miss y e)
    (hw : UniformWitness P x y a e F) (hj : j = 2 ∨ j = 1 ∧ P.miss x a)
    (hk : 13 ≤ (P.missing x).card) (z : V)
    (b : V → ℝ) (hb : ∀ t, b t ≤ ((G.p D t - 11 : ℕ) : ℝ)) :
    (∑ p ∈ specialEdges P x y z a e F, b p.2) ≤
      2 * ((P.missing x).card : ℝ) * ((G.deg x : ℝ) / D) * D /
        (((P.missing x).card : ℝ) - j - 6) :=
  (special_weight_le f a e F z b hb).trans (specials_scaled f he hw hj hk z)

end
end V6.Row.Retain
