import V6.FailCoverClean
import V6.FailCoverGreedy

/-! From a packed subfamily, remove paths that touch the forbidden
list. Twelve remaining paths suffice for four conflict-free choices. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

namespace Data
variable (q : Data G P x y e fixed R l)

variable {E : Finset (V × V)}

theorem four_paths (_hz : z ∈ q.S) (sub : E ⊆ q.paths z) (pack : q.packed z E)
    (B : Finset (Fin D)) (many : B.card + 12 ≤ E.card) :
    ∃ a : Fin 4 → V × V, Function.Injective a ∧ (∀ i, a i ∈ E) ∧
      (∀ i, Disjoint (q.colors z (a i)) B) ∧ (∀ i j, (a i).2 ≠ (a j).1) ∧
      (∀ i j, i ≠ j → Arms.Sites x y z (a i).1 (a j).1 (a i).2 (a j).2) := by
  let T := q.clean z E B
  have le : T ⊆ E := filter_subset _ _
  have sz : 12 ≤ T.card := by
    have cnt : E.card ≤ T.card+B.card := q.clean_card pack B
    omega
  have inj := q.middle_inj pack
  have inj' : Set.InjOn Prod.fst (T : Set (V × V)) := inj.mono (show ↑T ⊆ (E : Set (V × V))
    from fun _ hp => le hp)
  have self (p) (hp : p ∈ T) : p.2 ≠ p.1 :=
    (adj_ne (show P.adj p.1 p.2 from ⟨_,(q.path_info (sub (le hp))).2.2.2.2⟩)).symm
  obtain ⟨a,ai,am,ok⟩ := pick_four inj' self sz
  refine ⟨a,ai,fun i => le (am i),fun i => (mem_filter.mp (am i)).2,ok,?_⟩
  intro i j ne
  have diff : (a i).1 ≠ (a j).1 := fun same => ne (ai (inj' (am i) (am j) same))
  exact q.pair_sites (sub (le (am i))) (sub (le (am j))) diff (ok i j) (ok j i)

omit [Fintype V] in
theorem four_disjoint (pack : q.packed z E)
    {a : Fin 4 → V × V} (ai : Function.Injective a) (am : ∀ i, a i ∈ E)
    {i j : Fin 4} (ne : i ≠ j) :
    Disjoint (q.colors z (a i)) (q.colors z (a j)) :=
  pack _ (am i) _ (am j) fun eq => ne (ai eq)

end Data
end
end V6.FailCover
