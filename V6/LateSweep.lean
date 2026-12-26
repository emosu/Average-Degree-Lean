import V6.FSavingIdentity
import V6.DSpend
namespace V6.DCount.Late
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {k : ℕ}

def lost (P : Color V D) (x : V) (c i j : Fin D) : Finset V :=
  univ.filter fun t => t ≠ x ∧ P.miss t i ∧
    (¬ (P.sweep x i c).miss t c ∨
      ((P.sweep x i c).miss t c ∧ ¬ ((P.sweep x i c).sweep x j c).miss t j))

open Loss

def fullTests (P : Color V D) (x y : V) (I : Finset (Fin D)) :
    Tests (Space P x y) I V Unit := fun _ _ _ => univ

theorem all_capacity (s : Sweep (Space P x y) K V) :
    Capacity s (fullTests P x y K) (fun _ => 1) := by
  have h (B : Finset (Unit × V)) (t : V) :
      ((B.filter (fun z => z.2 = t)).card:ℝ) ≤ 1 := by
    have h₁ : (B.filter (fun z => z.2 = t)).card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      exact Prod.ext (Subsingleton.elim _ _) ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    exact_mod_cast h₁
  exact fun _ _ _ _ t => ⟨h _ t,h _ t⟩

theorem lost_le (h : P.Blank x y) (c : Outside P x) (Q : Space P x y)
    (hin : ∀ i ∈ K, P.miss x i) (i j : K) :
    ((lost Q.val x c i j).card : ℝ) ≤
      losses (trial h K hin c) (fullTests P x y K) Q i j := by
  let s := trial h K hin c
  let R := fullTests P x y K
  let A := firstLost s R Q i j
  let B := secondLost s R Q i j
  have sub : (lost Q.val x c i j).card ≤ (A ∪ B).card := by
    apply card_le_card_of_injOn (fun t => ((),t))
    · intro t ht
      obtain ⟨tx,mi,h₀|⟨h₀,h₁⟩⟩ := (mem_filter.mp ht).2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,⟨tx,mi⟩,fun z => h₀ z.2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,⟨tx,mi⟩,⟨tx,h₀⟩,fun z => h₁ z.2⟩)
    · exact fun _ _ _ _ e => (Prod.mk.inj e).2
  unfold losses
  exact_mod_cast sub.trans (card_union_le A B)


end
end V6.DCount.Late
