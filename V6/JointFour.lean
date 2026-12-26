import V6.JointFourBase
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The first use of the two-move lemma in Section 7. The argument also
works when the chosen label itself is missing at the root. -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D : ℕ} {P : Color V D} {x y z w v t u : V}
    {i j k c δ : Fin D} {K R : Finset (Fin D)} {E : Finset (V × V)}

variable [Fintype V] {b : ℕ} {B : V × V → Finset (Fin D)}

theorem one_label (h : P.Blank x y) (hd : ∀ z, P.deg x y z ≤ D)
    (cc : ¬ P.miss x c) (xi : P.miss x i) (xj : P.miss x j) (xk : P.miss x k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (id : i ≠ δ)
    (oriented : Oriented E) (all : ∀ p ∈ E, P.edge p.1 p.2 c ∧ p.2 ≠ x ∧
      P.miss p.2 δ ∧ P.Moves x y p.1 {i,j,k,c,δ}) : E.card ≤ 3 := by
  let on := E.filter fun p => P.link i δ x p.2
  let off := E.filter fun p => ¬ P.link i δ x p.2
  have a : on.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hx,lx⟩ := mem_filter.mp hp
    obtain ⟨hy,ly⟩ := mem_filter.mp hq
    obtain ⟨ep,nep,mp,_⟩ := all p hx
    obtain ⟨eq,neq,mq,_⟩ := all q hy
    have st := third id nep.symm (.inl xi) (.inr mp) (.inr mq) lx ly
    exact terminal_eq ep eq (st.resolve_left neq).symm
  have ci : c ≠ i := by rintro rfl; exact cc xi
  have ai := (sweep_at_x (P:=P) (i:=i) (j:=δ)).mpr xi
  have aj := (sweep_at_x (P:=P) (i:=i) (j:=δ)).mpr xj
  have ak := (sweep_at_x (P:=P) (i:=i) (j:=δ)).mpr xk
  have b : off.card ≤ 2 := by
    have hb : (P.sweep x i δ).Blank x y := h.transfer fun _ _ => sweep_adj
    have cap (z) : (P.sweep x i δ).deg x y z ≤ D := by rw [deg_sweep]; exact hd z
    refine at_most_two hb cap (mt sweep_at_x.mp cc) ai aj ak ij ik jk ?_ ?_
    · exact fun p hp hv => oriented p (mem_filter.mp hp).1 (mem_filter.mp hv).1
    intro p hp
    obtain ⟨he,lo⟩ := mem_filter.mp hp
    obtain ⟨ep,nep,mp,vp⟩ := all p he
    have cd : c ≠ δ := by rintro rfl; exact mp ⟨_,P.symm ep⟩
    refine ⟨(sweep_fixed ci cd).mpr ep,nep,(off_path lo).2.mpr mp,?_⟩
    apply (move_sweep (i:=i) (j:=δ) vp (by simp) (by simp) x).smaller
    intro l hl
    simp only [mem_insert,mem_singleton] at hl ⊢
    tauto
  have eq : on.card + off.card = E.card :=
    filter_card_add_filter_neg_card_eq_card (s:=E) (fun p => P.link i δ x p.2)
  omega

theorem occurrences (h : P.Blank x y) (hd : ∀ z, P.deg x y z ≤ D)
    (cc : ¬ P.miss x c) (oriented : Oriented E)
    (sub : R ⊆ P.missing x) (size : 4*b+3 ≤ R.card)
    (all : ∀ p ∈ E, P.edge p.1 p.2 c ∧ p.2 ≠ x ∧ P.miss p.2 δ ∧
      P.Moves x y p.1 (B p)ᶜ ∧ c ∉ B p ∧ δ ∉ B p ∧ (R ∩ B p).card ≤ b) :
    E.card ≤ 3 := by
  by_contra bad
  obtain ⟨F,fe,nf⟩ := exists_subset_card_eq (show 4 ≤ E.card by omega)
  let H := F.biUnion fun p => R ∩ B p
  have hs : H.card ≤ 4*b := by
    calc
      _ ≤ ∑ p ∈ F, (R ∩ B p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ F, b := sum_le_sum fun p hp => (all p (fe hp)).2.2.2.2.2.2
      _ = _ := by simp [nf]
  let J := R \ H
  have hJ : 3 ≤ J.card := by
    have hh : R ⊆ J ∪ H := by
      intro a ha
      by_cases h : a ∈ H
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
    have := (card_le_card hh).trans (card_union_le _ _)
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < J.card by omega)
  obtain ⟨i,hi,id⟩ : ∃ i ∈ J, i ≠ δ := by
    by_cases e : a=δ
    · exact ⟨b,hb,e ▸ ab.symm⟩
    exact ⟨a,ha,e⟩
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp (show 1 < (J.erase i).card by
    rw [card_erase_of_mem hi]; omega)
  obtain ⟨ji,hj⟩ := mem_erase.mp hj
  obtain ⟨ki,hk⟩ := mem_erase.mp hk
  have root {l} (hl : l ∈ J) : P.miss x l := mem_missing.mp (sub (mem_sdiff.mp hl).1)
  have fresh {p} (hp : p ∈ F) {l} (hl : l ∈ J) : l ∉ B p := fun u =>
    (mem_sdiff.mp hl).2 (mem_biUnion.mpr ⟨p,hp,mem_inter.mpr ⟨(mem_sdiff.mp hl).1,u⟩⟩)
  have impossible : F.card ≤ 3 := by
    refine one_label h hd cc (root hi) (root hj) (root hk) ji.symm ki.symm jk id
      (fun p hp hq => oriented p (fe hp) (fe hq)) ?_
    intro p hp
    obtain ⟨ep,nep,mp,mv,nc,nd,_⟩ := all p (fe hp)
    refine ⟨ep,nep,mp,mv.smaller ?_⟩
    intro l hl
    apply mem_compl.mpr
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl
    · exact fresh hp hi
    · exact fresh hp hj
    · exact fresh hp hk
    · exact nc
    · exact nd
  omega

end
end V6.Joint
