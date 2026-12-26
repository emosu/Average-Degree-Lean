import V6.Concentration
import V6.FanStep

/-! Endpoint counts for the omission of an adaptively chosen last color.
The oriented edge set E is deterministic. Each relevant terminal determines
its source, and conversely. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}

def hit (P : Color V D) (E : Finset (V × V)) (i j : Fin D) (t : V) : Prop :=
  P.miss t j ∧ ∃ w, (w,t) ∈ E ∧ P.edge t w i

def Y (P : Color V D) (E : Finset (V × V)) (i j : Fin D) : ℝ :=
  (univ.filter (hit P E i j)).card

def pairs (P : Color V D) (E : Finset (V × V)) (i j : Fin D) :=
  E.filter fun p => P.edge p.1 p.2 i ∧ P.miss p.2 j

theorem Y_pairs (P : Color V D) (E : Finset (V × V)) (i j : Fin D) :
    Y P E i j = ((pairs P E i j).card:ℝ) := by
  have eq : univ.filter (hit P E i j) = (pairs P E i j).image Prod.snd := by
    ext t
    constructor
    · intro ht
      obtain ⟨_,m,w,hw,tw⟩ := mem_filter.mp ht
      exact mem_image.mpr ⟨(w,t),mem_filter.mpr ⟨hw,P.symm tw,m⟩,rfl⟩
    · intro ht
      obtain ⟨⟨w,t⟩,hp,rfl⟩ := mem_image.mp ht
      obtain ⟨hw,wt,m⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_univ _,m,w,hw,P.symm wt⟩
  have inj : Set.InjOn Prod.snd (pairs P E i j : Set (V × V)) := by
    rintro ⟨w,t⟩ a ⟨v,t'⟩ b (e : t = t')
    subst t'
    have l := P.det (P.symm (mem_filter.mp a).2.1) (P.symm (mem_filter.mp b).2.1)
    exact Prod.ext l rfl
  rw [Y,eq,card_image_of_injOn inj]

theorem Y_cap (h : (E.image Prod.fst).card ≤ D) (P : Color V D) (i j : Fin D) :
    Y P E i j ≤ D := by
  rw [Y_pairs,Nat.cast_le]
  have inj : Set.InjOn Prod.fst (pairs P E i j : Set (V × V)) := by
    rintro ⟨w,t⟩ a ⟨w',t'⟩ b (e : w = w')
    subst w'
    exact Prod.ext rfl (P.det (mem_filter.mp a).2.1 (mem_filter.mp b).2.1)
  rw [← card_image_of_injOn inj]
  exact (card_le_card (image_subset_image (filter_subset _ _))).trans h

theorem Y_nonneg (P : Color V D) (E : Finset (V × V)) (i j : Fin D) :
    0 ≤ Y P E i j := Nat.cast_nonneg _

omit [Fintype V] in
theorem hit_flip (Q : Space P x y) (ht : ¬ Q.val.touches x y i j t)
    (hi : hit Q.val E i j t) : hit (flipAt i j t Q).val E j i t := by
  obtain ⟨m,w,hw,tw⟩ := hi
  rw [flip_val,if_neg ht]
  refine ⟨?_,w,hw,?_⟩
  · rwa [change_miss,if_pos (show Q.val.link i j t t from .refl),Equiv.swap_apply_left]
  · rwa [change_edge,if_pos (show Q.val.link i j t t from .refl),Equiv.swap_apply_right]

theorem hit_exceptional (P : Color V D) (E : Finset (V × V))
    (x y : V) (hij : i ≠ j) :
    ((univ.filter (hit P E i j)).filter (P.touches x y i j)).card ≤ 4 := by
  refine le_trans (card_le_card ?_) (exceptional_card (P := P) univ x y hij.symm)
  intro v hv
  obtain ⟨hv,ht⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩,
    ht.imp link_flip.mp link_flip.mp⟩

theorem Y_flip (Q : Space P x y) (E : Finset (V × V)) (t : V) (hij : i ≠ j)
    (a b : Fin D) (hb : b = i ∨ b = j) :
    Y Q.val E a b ≤ Y (flipAt i j t Q).val E a b + 2 := by
  let U := univ.filter (hit Q.val E a b)
  let W := univ.filter (hit (flipAt i j t Q).val E a b)
  have sub : U ⊆ W ∪ U.filter (Q.val.link i j t) := by
    intro v hv
    by_cases hl : Q.val.link i j t v
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,hl⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    rw [flip_val]
    split
    · exact (mem_filter.mp hv).2
    · obtain ⟨_,m,w,hw,vw⟩ := mem_filter.mp hv
      exact ⟨by rwa [change_miss,if_neg hl],w,hw,by rwa [change_edge,if_neg hl]⟩
  have loss : (U.filter (Q.val.link i j t)).card ≤ 2 := by
    refine le_trans (card_le_card ?_)
      (comp_card (P := Q.val) (i := b) (j := if b = i then j else i) univ t
        (by rcases hb with rfl|rfl <;> simp [hij,hij.symm]))
    intro v hv
    obtain ⟨hv,hl⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩,?_⟩
    rcases hb with rfl|rfl
    · simpa using hl
    · simpa [hij.symm] using (link_flip.mp hl)
  have sz : U.card ≤ W.card + 2 := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left loss _))
  unfold Y
  exact_mod_cast sz

end
end V6.FailOmit
