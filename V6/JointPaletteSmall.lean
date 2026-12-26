import V6.JointPalette
import V6.JointDropBase
import V6.InitialNumericGraph

/-! Small terminals. The actual palette depends on the coloring as
well as on the edge color. Its union is controlled before charging a
uniform maximum at each fixed vertex v. -/
namespace V6.Joint
open Color Graph Graph.Chain Real Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] {D l : ℕ} {G : Graph V} {P : Color V D} {x y u v w t : V}
  {I K : Finset (Fin D)} {g e : Fin D} {fixed : Bool} {X : Finset V}

def smallEnds (G : Graph V) (D : ℕ) (x v : V) :=
  ((G.N v).erase x).filter fun t => (G.p D t:ℝ) ≤ (log D)^2

namespace Plan

def «omit» (p : Plan P x y e fixed I l X) (v : V) (g : Fin D) :=
  dropColors P x e fixed ∪
    if regular P x y v fixed I l g then p.H v g else {DCount.Initial.edgeLabel P x v e}

def atEnd (p : Plan P x y e fixed I l X) (v t : V) :=
  ∑ g, if P.edge v t g then ((P.missing t ∩ p.omit v g).card:ℝ) else 0

def small (G : Graph V) (p : Plan P x y e fixed I l X) :=
  ∑ v ∈ X, ∑ t ∈ smallEnds G D x v, p.atEnd v t

def bank (p : Plan P x y e fixed I l X) (v : V) :=
  (dropColors P x e fixed ∪ {DCount.Initial.edgeLabel P x v e}) ∪ univ.biUnion (p.H v)

omit [Fintype V] in
theorem bank_card (p : Plan P x y e fixed I l X) (hv : v ∈ X) :
    (p.bank v).card ≤ (dropColors P x e fixed).card + 1 +
      paletteSize fixed I l * (1+paletteSize fixed I l) := by
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (by rw [card_singleton])) (p.size v hv))

omit [Fintype V] in
theorem end_bound (p : Plan P x y e fixed I l X) (v t : V)
    (B : ℝ) (pos : 0 ≤ B)
    (bound : ∀ g, P.edge v t g →
      ((P.missing t ∩ p.omit v g).card:ℝ) ≤ B) : p.atEnd v t ≤ B := by
  unfold atEnd
  rw [← sum_filter]
  have one : (univ.filter (fun g => P.edge v t g)).card ≤ 1 :=
    card_le_one.mpr fun _ a _ b => P.uniq (mem_filter.mp a).2 (mem_filter.mp b).2
  have s := sum_le_card_nsmul (univ.filter (fun g => P.edge v t g))
    (fun g => ((P.missing t ∩ p.omit v g).card:ℝ)) B
    (fun g hg => bound g (mem_filter.mp hg).2)
  rw [nsmul_eq_mul] at s
  exact s.trans (mul_le_of_le_one_left pos (by exact_mod_cast one))

omit [Fintype V] in
theorem end_union (p : Plan P x y e fixed I l X) (v t : V) :
    p.atEnd v t ≤ ((P.missing t ∩ p.bank v).card:ℝ) := by
  refine p.end_bound v t _ (Nat.cast_nonneg _) fun g _ => Nat.cast_le.mpr (card_le_card ?_)
  refine inter_subset_inter (Subset.refl _) ?_
  intro c hc
  rcases mem_union.mp hc with h | h
  · exact mem_union_left _ (mem_union_left _ h)
  split at h
  · exact mem_union_right _ (mem_biUnion.mpr ⟨g,mem_univ _,h⟩)
  · exact mem_union_left _ (mem_union_right _ h)

omit [Fintype V] in
theorem end_size (p : Plan P x y e fixed I l X) (hv : v ∈ X) (t : V) :
    p.atEnd v t ≤ ((dropColors P x e fixed).card:ℝ) + paletteSize fixed I l := by
  refine p.end_bound v t _ (by positivity) fun g _ => ?_
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  refine (card_le_card inter_subset_right).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  split
  · next reg => exact (p.good v hv g reg).1.size
  · rw [card_singleton]
    unfold paletteSize
    omega

theorem small_subset (f : Frame G P x y) (v : V) :
    smallEnds G D x v ⊆ insert y (P.smallNbr x y v) := by
  intro t ht
  obtain ⟨nt,small⟩ := mem_filter.mp ht
  obtain ⟨tx,adj⟩ := mem_erase.mp nt
  by_cases ty : t = y
  · exact mem_insert.mpr (.inl ty)
  exact mem_insert_of_mem (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,(f.E _ _).mpr (mem_N.mp adj),tx,ty⟩,
      by rw [f.deg]; exact small⟩)

omit [Fintype V] in
theorem max_nn (P : Color V D) (S : Finset V) (hd : 2 ≤ D) :
    0 ≤ P.maxMiss S hd := by
  obtain ⟨i,hi⟩ := color_nonempty hd
  exact (le_sup'_iff (color_nonempty hd)).mpr ⟨i,hi,Nat.cast_nonneg _⟩

theorem small_at (f : Frame G P x y) (hd : 2 ≤ D) (Q : Space P x y)
    (p : Plan Q.val x y e fixed I l X) (hv : v ∈ X) :
    (∑ t ∈ smallEnds G D x v, p.atEnd v t) ≤
      (((dropColors Q.val x e fixed).card:ℝ)+1+(paletteSize fixed I l:ℝ)*(1+paletteSize fixed I l)) *
        (Q.val.maxMiss (P.smallNbr x y v) hd + 1) := by
  let S := P.smallNbr x y v
  let B := p.bank v
  have yn : y ∉ S := fun m => (mem_filter.mp (mem_filter.mp m).1).2.2.2 rfl
  have b : (B.card:ℝ) ≤ ((dropColors Q.val x e fixed).card:ℝ)+1+(paletteSize fixed I l:ℝ)*(1+paletteSize fixed I l) := by
    exact_mod_cast p.bank_card hv
  have sub := small_subset f v
  calc
    _ ≤ ∑ t ∈ smallEnds G D x v, ((Q.val.missing t ∩ B).card:ℝ) :=
      sum_le_sum fun t _ => p.end_union v t
    _ ≤ ∑ t ∈ insert y S, ((Q.val.missing t ∩ B).card:ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.cast_nonneg _
    _ ≤ (B.card:ℝ) + B.card * Q.val.maxMiss S hd := by
      rw [sum_insert yn]
      exact add_le_add (Nat.cast_le.mpr (card_le_card inter_subset_right))
        (Eta.count Q.val S S (Subset.refl _) B hd)
    _ = (B.card:ℝ) * (Q.val.maxMiss S hd + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right b (add_nonneg (max_nn _ _ _) zero_le_one)

theorem small_point (f : Frame G P x y) (hd : 2 ≤ D) (Q : Space P x y)
    (p : Plan Q.val x y e fixed I l X) (sub : X ⊆ G.N x) :
    p.small G ≤ (((dropColors Q.val x e fixed).card:ℝ)+1+(paletteSize fixed I l:ℝ)*(1+paletteSize fixed I l)) *
      (∑ v ∈ G.N x, (Q.val.maxMiss (P.smallNbr x y v) hd + 1)) := by
  rw [mul_sum]
  exact (sum_le_sum (s := X) fun _ hv => small_at f hd Q p hv).trans
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
      mul_nonneg (by positivity) (add_nonneg (max_nn _ _ _) zero_le_one))

end Plan

def labelBill (G : Graph V) (p : Plan P x y e fixed I l X) :=
  ∑ v ∈ X, ∑ t ∈ (G.N v).erase x, p.atEnd v t

end
end V6.Joint