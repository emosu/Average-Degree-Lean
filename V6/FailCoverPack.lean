import V6.FailCoverPre

/-! The union of the two-color sets in a maximum packing is a
transversal. The packing and its union are chosen after seeing the
coloring, separately at each failure. -/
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

variable {X A' : Finset (V × V)} {b : ℕ}

def paths (z : V) : Finset (V × V) :=
  univ.filter fun p => p.1 ∈ G.N z ∧ p.2 ∈ q.pickedEnds z p.1

def colors (_q : Data G P x y e fixed R l) (z : V) (p : V × V) : Finset (Fin D) :=
  {edgeLabel P z p.1 e, edgeLabel P p.1 p.2 e}

def packed (z : V) (X : Finset (V × V)) :=
  ∀ p ∈ X, ∀ p' ∈ X, p ≠ p' → Disjoint (q.colors z p) (q.colors z p')

def bounded (z : V) (X : Finset (V × V)) (b : ℕ) :=
  ∀ A ⊆ X, q.packed z A → A.card ≤ b

def hit (_q : Data G P x y e fixed R l) (z : V) (X : Finset (V × V)) (H : Finset (Fin D)) :=
  ∀ p ∈ X, edgeLabel P z p.1 e ∈ H ∨ edgeLabel P p.1 p.2 e ∈ H

theorem path_info (hp : p ∈ q.paths z) :
    p.1 ∈ G.N z ∧ p.2 ∈ q.pickedEnds z p.1 ∧ p.2 ∈ G.N p.1 ∧
      P.edge z p.1 (edgeLabel P z p.1 e) ∧ P.edge p.1 p.2 (edgeLabel P p.1 p.2 e) := by
  obtain ⟨_,a,c⟩ := mem_filter.mp hp
  have he := (mem_filter.mp (mem_filter.mp c).1).1
  obtain ⟨_,_,zw,_,wt,_⟩ := live_info he
  exact ⟨a,c,(mem_filter.mp he).1,zw,wt⟩

omit [Fintype V] in
theorem insert_packed (ha : q.packed z A')
    (free : ∀ p' ∈ A', Disjoint (q.colors z p) (q.colors z p')) :
    q.packed z (insert p A') := by
  intro i hi j hj ne
  rcases mem_insert.mp hi with ip|mi
  · subst i
    exact free _ ((mem_insert.mp hj).resolve_left ne.symm)
  rcases mem_insert.mp hj with jp|mj
  · subst j
    exact (free _ mi).symm
  exact ha i mi j mj ne

omit [Fintype V] in
theorem maximum (z : V) (X : Finset (V × V)) :
    ∃ A ⊆ X, q.packed z A ∧ (∀ B ⊆ X, q.packed z B → B.card ≤ A.card) ∧
      q.hit z X (A.biUnion (q.colors z)) := by
  let choices := X.powerset.filter (q.packed z)
  have empty : ∅ ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [packed]⟩
  obtain ⟨A,hA,best⟩ := exists_max_image choices Finset.card ⟨∅,empty⟩
  have sub : A ⊆ X := mem_powerset.mp (mem_filter.mp hA).1
  have ok : q.packed z A := (mem_filter.mp hA).2
  have maxA (B) (sb : B ⊆ X) (hb : q.packed z B) : B.card ≤ A.card :=
    best B (mem_filter.mpr ⟨mem_powerset.mpr sb,hb⟩)
  refine ⟨A,sub,ok,maxA,?_⟩
  intro p hp
  by_contra bad
  have no (i) (hi : i ∈ q.colors z p) : i ∉ A.biUnion (q.colors z) := by
    rcases mem_insert.mp hi with rfl|h
    · exact fun m => bad (.inl m)
    rw [mem_singleton.mp h]
    exact fun m => bad (.inr m)
  have pa : p ∉ A := fun m => no _ (mem_insert_self _ _)
    (mem_biUnion.mpr ⟨p,m,mem_insert_self _ _⟩)
  have free (p') (m : p' ∈ A) : Disjoint (q.colors z p) (q.colors z p') :=
    disjoint_left.mpr fun i hi hi' => no _ hi (mem_biUnion.mpr ⟨p',m,hi'⟩)
  have cnt := maxA _ (insert_subset hp sub) (q.insert_packed ok free)
  rw [card_insert_of_not_mem pa] at cnt
  omega

omit [Fintype V] in
theorem hit_exists (bound : q.bounded z X b) :
    ∃ H : Finset (Fin D), H.card ≤ 2*b ∧ q.hit z X H := by
  obtain ⟨A,sub,ok,_,hitA⟩ := q.maximum z X
  refine ⟨_,?_,hitA⟩
  refine card_biUnion_le.trans ((sum_le_card_nsmul A _ 2 fun p _ => card_le_two).trans ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (bound A sub ok)

theorem path_sum (z : V) (a : V → V → ℝ) :
    (∑ p ∈ q.paths z, a p.1 p.2) = ∑ w ∈ G.N z, ∑ t ∈ q.pickedEnds z w, a w t := by
  have full (s : Finset V) (f : V → ℝ) :
      (∑ t ∈ s, f t) = ∑ t, if t ∈ s then f t else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [paths,sum_filter,Fintype.sum_prod_type,full (G.N z)]
  apply sum_congr rfl
  intro w _
  by_cases hw : w ∈ G.N z
  · simp only [hw,true_and,if_true]
    exact (full _ _).symm
  simp [hw]

end Data
end
end V6.FailCover
