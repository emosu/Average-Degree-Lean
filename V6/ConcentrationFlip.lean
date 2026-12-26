import V6.Sweep

/-!
An involution on the prescribed coloring space. It interchanges the colors
on the component of the chosen vertex precisely when that component avoids
both endpoints of the blank.
-/
namespace V6.Color
open Finset
open scoped Classical
noncomputable section
variable {V : Type} {Δ : ℕ} {P : Color V Δ} {x y u v t : V} {i j : Fin Δ}

def touches (P : Color V Δ) (x y : V) (i j : Fin Δ) (t : V) :=
  P.link i j t x ∨ P.link i j t y

theorem change_link : (P.change i j t).link i j u v ↔ P.link i j u v := by
  unfold change
  exact repaint_link

theorem change_twice : (P.change i j t).change i j t = P := by
  apply same_edges
  intro a b c
  rw [change_edge, change_edge, change_link]
  by_cases h : P.link i j t a <;> simp [h]

def flipAt (i j : Fin Δ) (t : V) (Q : Space P x y) : Space P x y :=
  if h : Q.val.touches x y i j t then Q else
    ⟨Q.val.change i j t, fun u v => change_adj.trans (Q.property.1 u v),
      fun c => by
        rw [change_miss, if_neg (fun a => h (Or.inl a))]
        exact Q.property.2.1 c,
      fun c => by
        rw [change_miss, if_neg (fun a => h (Or.inr a))]
        exact Q.property.2.2 c⟩

theorem flip_val (Q : Space P x y) :
    (flipAt i j t Q).val =
      if Q.val.touches x y i j t then Q.val else Q.val.change i j t := by
  unfold flipAt
  split <;> rfl

theorem flip_inv (i j : Fin Δ) (t : V) :
    Function.Involutive (flipAt (P := P) (x := x) (y := y) i j t) := by
  intro Q
  apply Subtype.ext
  rw [flip_val, flip_val]
  by_cases h : Q.val.touches x y i j t
  · simp [h]
  · have ht : ¬ (Q.val.change i j t).touches x y i j t :=
      by simpa only [touches, change_link] using h
    simp [h, ht, change_twice]

def flipPerm (P : Color V Δ) (x y : V) (i j : Fin Δ) (t : V) : Equiv.Perm (Space P x y) :=
  ⟨flipAt i j t, flipAt i j t, flip_inv i j t, flip_inv i j t⟩

theorem flip_miss (Q : Space P x y)
    (ht : ¬ Q.val.touches x y i j t) (hi : Q.val.miss t i) :
    (flipAt i j t Q).val.miss t j := by
  rw [flip_val, if_neg ht, change_miss, if_pos (show Q.val.link i j t t from .refl),
    Equiv.swap_apply_right]
  exact hi

variable [Fintype V]

/-- For each color the number of missing vertices on a component is ≤ 2. -/
theorem comp_card (S : Finset V) (t : V) (hij : i ≠ j) :
    ((S.filter (fun v => P.miss v i)).filter (P.link i j t)).card ≤ 2 := by
  by_contra! hn
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hn
  simp only [mem_filter] at ha hb hc
  have hh := third hij hab (Or.inl ha.1.2) (Or.inl hb.1.2) (Or.inl hc.1.2)
    ((link_symm ha.2).trans hb.2) ((link_symm ha.2).trans hc.2)
  exact hh.elim hac.symm hbc.symm

theorem exceptional_card (S : Finset V) (x y : V) (hij : i ≠ j) :
    ((S.filter (fun v => P.miss v i)).filter (P.touches x y i j)).card ≤ 4 := by
  let U := S.filter (fun v => P.miss v i)
  have h : U.filter (P.touches x y i j) ⊆ U.filter (P.link i j x) ∪ U.filter (P.link i j y) := by
    intro v hv
    obtain ⟨hu, hv⟩ := mem_filter.mp hv
    exact mem_union.mpr (hv.imp (fun a => mem_filter.mpr ⟨hu,link_symm a⟩)
      (fun a => mem_filter.mpr ⟨hu,link_symm a⟩))
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (comp_card S x hij) (comp_card S y hij)))

/-- At most two missing i-incidences can be lost in the interchange. -/
theorem flip_count (Q : Space P x y) (S : Finset V) (t : V) (hij : i ≠ j)
    (c : Fin Δ) (hc : c = i ∨ c = j) :
    (S.filter (fun v => Q.val.miss v c)).card ≤
      (S.filter (fun v => (flipAt i j t Q).val.miss v c)).card + 2 := by
  let U := S.filter (fun v => Q.val.miss v c)
  let W := S.filter (fun v => (flipAt i j t Q).val.miss v c)
  have h : U ⊆ W ∪ U.filter (Q.val.link i j t) := by
    intro v hv
    by_cases hl : Q.val.link i j t v
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hv,hl⟩))
    refine mem_union.mpr (.inl (mem_filter.mpr ⟨(mem_filter.mp hv).1, ?_⟩))
    rw [flip_val]
    split
    · exact (mem_filter.mp hv).2
    · rw [change_miss, if_neg hl]
      exact (mem_filter.mp hv).2
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  rcases hc with rfl | rfl
  · exact comp_card S t hij
  · have he : Q.val.link i c t = Q.val.link c i t :=
      funext fun _ => propext link_flip
    rw [he]
    exact comp_card S t hij.symm

end
end V6.Color
