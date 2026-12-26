import V6.Kempe
import Mathlib.Data.Finset.Card

namespace V6.Color
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {D : ℕ} {P : Color V D} {x y z u v : V} {i j : Fin D}

/-- Count vacant incidences in the subgraph induced on S. -/
def holes (P : Color V D) (i : Fin D) (S : Finset V) :=
  S.filter fun u => ¬ ∃ v ∈ S, P.edge u v i

variable {S : Finset V}
private theorem one_more : (P.holes i (insert v S)).card ≤ (P.holes i S).card + 1 := by
  apply le_trans _ (card_insert_le v (P.holes i S))
  apply card_le_card
  intro w hw
  obtain ⟨hw, he⟩ := mem_filter.mp hw
  rcases mem_insert.mp hw with h | h
  · exact mem_insert.mpr (Or.inl h)
  exact mem_insert_of_mem (mem_filter.mpr ⟨h,fun ⟨t, ht, hwt⟩ =>
    he ⟨t,mem_insert_of_mem ht,hwt⟩⟩)

private theorem one_less (hu : u ∈ S) (hv : v ∉ S) (he : P.edge u v i) :
    (P.holes i (insert v S)).card < (P.holes i S).card := by
  apply card_lt_card
  constructor
  · intro w hw
    obtain ⟨hw,h⟩ := mem_filter.mp hw
    have hn : w ≠ v := by
      rintro rfl
      exact h ⟨u,mem_insert_of_mem hu,P.symm he⟩
    exact mem_filter.mpr ⟨(mem_insert.mp hw).resolve_left hn,
      fun ⟨t, ht, hwt⟩ => h ⟨t,mem_insert_of_mem ht,hwt⟩⟩
  · intro h
    have hu' : u ∈ P.holes i S := by
      refine mem_filter.mpr ⟨hu,?_⟩
      rintro ⟨t, ht, ht'⟩
      exact hv (P.det ht' he ▸ ht)
    exact (mem_filter.mp (h hu')).2 ⟨v,mem_insert_self _ _,he⟩

private theorem extend (h : P.link i j x y) (hx : x ∈ S)
    (hs : (P.holes i S).card + (P.holes j S).card ≤ 2) :
    ∃ T : Finset V, S ⊆ T ∧ y ∈ T ∧ (P.holes i T).card + (P.holes j T).card ≤ 2 := by
  induction h with
  | refl => exact ⟨S,Subset.rfl,hx,hs⟩
  | @tail u v _ he ih =>
    obtain ⟨T, ht, hu, hc⟩ := ih
    by_cases hv : v ∈ T
    · exact ⟨T,ht,hv,hc⟩
    refine ⟨insert v T,Subset.trans ht (subset_insert v T),mem_insert_self _ _,?_⟩
    rcases he with hi | hj
    · have := one_less hu hv hi
      have := one_more (P := P) (i := j) (v := v) (S := T)
      omega
    · have := one_less hu hv hj
      have := one_more (P := P) (i := i) (v := v) (S := T)
      omega

/-- Three different vertices of a two-colour component cannot all be ends. -/
theorem third [Fintype V] (_hne : i ≠ j) (hxy : x ≠ y)
    (hx : P.miss x i ∨ P.miss x j) (hy : P.miss y i ∨ P.miss y j)
    (hz : P.miss z i ∨ P.miss z j) (h1 : P.link i j x y) (h2 : P.link i j x z) :
    z = x ∨ z = y := by
  have single (c : Fin D) : (P.holes c {x}).card ≤ 1 :=
    (card_le_card (filter_subset _ _)).trans (by simp)
  obtain ⟨S,hs,hyS,hc⟩ := extend h1 (mem_singleton_self x) (Nat.add_le_add (single i) (single j))
  have hxS := hs (mem_singleton_self x)
  obtain ⟨T,ht,hzT,hc'⟩ := extend h2 hxS hc
  have hmem {u : V} (hu : u ∈ T) (hm : P.miss u i ∨ P.miss u j) :
      u ∈ P.holes i T ∪ P.holes j T := by
    apply mem_union.mpr
    rcases hm with hm | hm
    · exact .inl (mem_filter.mpr ⟨hu,fun ⟨v,_,a⟩ => hm ⟨v,a⟩⟩)
    · exact .inr (mem_filter.mpr ⟨hu,fun ⟨v,_,a⟩ => hm ⟨v,a⟩⟩)
  have sub : ({z,x,y} : Finset V) ⊆ P.holes i T ∪ P.holes j T := by
    simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨hmem hzT hz,hmem (ht hxS) hx,hmem (ht hyS) hy⟩
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans hc')
  by_contra n
  push_neg at n
  simp [n.1,n.2,hxy] at bound

end
end V6.Color
