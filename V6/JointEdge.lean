import V6.JointEdgeBase

/-! Opposite orientations cannot both be heavy. At a primed terminal
in the fixed range the total deficiency already fits the threshold.
In the unbounded range every counted absence there would be regular,
contradicting the protected paths or the previous layer. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
    {x y t v : V} {e c δ : Fin D} {I R C K : Finset (Fin D)}
    {H : V → Fin D → Finset (Fin D)} {p q : V × V} {fixed : Bool} {j n b r l M : ℕ}

theorem primed_no_counts (h : G.Critical D) (f : Frame G P x y)
    (a : Room P x I R false l b r n) (sup : ∀ d ∈ C, Supply P x y d R false j n r)
    (ht : t ∈ primed G P x y e false I l) (K : Finset (Fin D)) :
    counts P x t e R false K C = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨d,hd⟩
  obtain ⟨md,ne,_,_,test⟩ := mem_filter.mp hd
  have miss := mem_missing.mp md
  obtain ⟨i,ei⟩ := primed_edge ht
  have adj : P.adj x t := ⟨i,ei⟩
  have tx := (adj_ne adj).symm
  have di : d ≠ i := by rintro rfl; exact miss ⟨_,P.symm ei⟩
  have reg : regular P x y t false I l d := by
    by_contra no
    exact Bool.false_ne_true (nonregular_fixed f.B
      (mem_filter.mp (mem_filter.mp ht).1).1 ei di ne no).1
  obtain ⟨J,mv,free⟩ := reg
  have cap : (R ∩ J).card ≤ b := (card_le_card inter_subset_right).trans (a.cap mv)
  have sparse : 3*(R ∩ J).card ≤ R.card := by
    have p := (Nat.mul_le_mul_right (2*b+5) a.pos).trans (a.large rfl).2
    omega
  have no := regular_outside f.B ((f.deg t).le.trans (h.cap t)) mv.move tx miss free a.sub sparse
  rcases test with inside|eligible|dc
  · exact no.1 (mem_missing.mp inside)
  · exact no.2 eligible
  exact no_supply f.B adj a mv free (sup d dc) miss

theorem primed_counts_le (h : G.Critical D) (f : Frame G P x y)
    (a : Room P x I R fixed l b r n) (sup : ∀ d ∈ C, Supply P x y d R fixed j n r)
    (threshold : fixed = true → Real.log D ≤ (M:ℝ))
    (ht : t ∈ primed G P x y e fixed I l) (K : Finset (Fin D)) :
    (counts P x t e R fixed K C).card ≤ M := by
  cases fixed
  · rw [primed_no_counts h f a sup ht K,card_empty]; exact Nat.zero_le _
  have p := ((mem_filter.mp ht).2 rfl).1.trans (threshold rfl)
  have adj : P.adj x t := primed_edge ht
  have tx := (adj_ne adj).symm
  have ty : t ≠ y := by rintro rfl; exact f.B.empty adj
  refine (card_le_card (show counts P x t e R true K C ⊆ P.missing t
    from filter_subset _ _)).trans ?_
  rw [missing_card_other tx ty,f.deg]
  exact Nat.cast_le (α:=ℝ) |>.mp p

theorem colored_heavy (h : G.Critical D) (f : Frame G P x y)
    (a : Room P x I R fixed l b r n) (budget : 2*b+j+10 ≤ n)
    (sup : ∀ d ∈ C, Supply P x y d R fixed j n r)
    (size : b+1 ≤ M) (threshold : fixed = true → Real.log D ≤ (M:ℝ))
    (e : Fin D) (H : V → Fin D → Finset (Fin D)) (c : Fin D) :
    ((colored G P x y e fixed I l R H C c).filter fun p =>
      M < (edgeList P x e R fixed H C c p).card).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp,lp⟩ := mem_filter.mp hp
  obtain ⟨hq,lq⟩ := mem_filter.mp hq
  have two := heavy_pair (K:=fun p => H p.1 c) (L:=edgeList P x e R fixed H C c)
    f.B (fun z => (f.deg z).le.trans (h.cap z)) (colored_outside f.B a sup hp)
    a budget (fun _ => colored_listed a sup) hp hq (size.trans_lt lp) (size.trans_lt lq)
  refine two.resolve_right fun eq => ?_
  have pt : p.2 ∈ primed G P x y e fixed I l := by
    have qt := (mem_filter.mp hq).2.1
    rw [← eq] at qt
    exact qt
  exact (not_lt_of_ge (primed_counts_le h f a sup threshold pt (H p.1 c))) lp

end
end V6.Joint
