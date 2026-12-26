import V6.FanStep

namespace V6.Graph.Chain
open Color Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y w v t k z : V} {e b i c a : Fin D}

structure Small (G : Graph V) (D : ℕ) (x : V) : Prop where
  crit : G.Critical D
  Dmin : 31 ≤ D
  low : G.deg x ≤ 10

theorem Small.high (h : Small G D x) (e : G.adj x y) : 10 < G.deg y := by
  have := h.crit.val_degree e
  unfold p at this
  have := h.low
  have := h.Dmin
  omega

/-- Even with two low vertices and one designated color to avoid, a
common spare is available. The blank saves the last unit at x. -/
theorem spare (h : Small G D x) (f : Frame G P x y)
    (lt : G.deg t ≤ 10) (lz : G.deg z ≤ 10) (b : Fin D) :
    ∃ i, P.miss x i ∧ P.miss t i ∧ P.miss z i ∧ i ≠ b := by
  have mx := missing_card_start f.B.empty ((f.deg x).le.trans (h.crit.cap x))
  rw [f.deg] at mx
  have lo := h.low
  have hy := h.high f.blank
  have hd := h.Dmin
  have narrow : ((P.missing x)ᶜ).card ≤ 9 := by
    rw [card_compl, Fintype.card_fin, mx]
    omega
  have sm {v} (hv : G.deg v ≤ 10) : ((P.missing v)ᶜ).card ≤ 10 := by
    by_cases ve : v = x
    · exact ve.symm ▸ (le_trans narrow (by decide : 9 ≤ 10))
    have vy : v ≠ y := fun eq => (not_le.mpr hy) (eq ▸ hv)
    rw [card_compl, Fintype.card_fin, missing_card_other ve vy, f.deg]
    omega
  by_contra n
  have sub : (univ : Finset (Fin D)) ⊆
      (P.missing x)ᶜ ∪ (P.missing t)ᶜ ∪ (P.missing z)ᶜ ∪ {b} := by
    intro i _
    by_contra g
    simp only [mem_union, mem_compl, mem_singleton, mem_missing] at g
    push_neg at g
    exact n ⟨i,g.1.1.1,g.1.1.2,g.1.2,g.2⟩
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have b1 := card_union_le ((P.missing x)ᶜ ∪ (P.missing t)ᶜ) (P.missing z)ᶜ
  have b2 := card_union_le (P.missing x)ᶜ (P.missing t)ᶜ
  rw [card_univ, Fintype.card_fin, card_singleton] at bound
  have := sm lt
  have := sm lz
  omega

theorem Test.excludes (h : Small G D x) (f : Frame G P x y)
    (r : Test G P x y c t) (m : P.miss x c) : False := by
  rcases r.event with ⟨a,_⟩ | ⟨e,_⟩
  · exact f.B.block.disj f.B.ne f.B.empty m a
  obtain ⟨i, mi, mt, _⟩ := spare h f r.low h.low c
  obtain ⟨j, mj⟩ := exists_miss_end f.B.empty ((f.deg y).le.trans (h.crit.cap y))
  have tt := (reach_start.extend m e).same reach_start f.B.block f.B.ne f.B.empty mt mi mj
  exact f.B.empty ⟨_, P.symm (tt ▸ e)⟩

omit [Fintype V] in
private theorem changeFixed (P : Color V D) (x : V) (be : b ≠ e) (bi : b ≠ i) :
    Fixed P (P.change e i x) b := by
  intro r s
  rw [change_edge, Equiv.swap_apply_of_ne_of_ne be bi, ite_self]

/-- One advance, preserving a test at another vertex k. -/
theorem advance (h : Small G D x) (f : Frame G P x y)
    (ew : P.edge x w c) (r : Test G P x y c t) (me : P.miss y e) (ec : e ≠ c)
    (g : Test G P x k b z) (kx : k ≠ x) (ky : k ≠ y) :
    ∃ Q, Frame G Q x w ∧ Q.miss w c ∧
      (∀ j, P.sees x j → j ≠ c → j ≠ e → Fixed P Q j) ∧ Test G Q x k b z ∧
      (b ≠ c → (P.miss x b ∨ b = e) → Q.miss x b) := by
  obtain ⟨i,mx,mt,mz,ib⟩ := spare h f r.low g.low b
  have ic : i ≠ c := fun eq => mx ⟨_,eq.symm ▸ ew⟩
  have ie : i ≠ e := fun eq => f.B.block.disj f.B.ne f.B.empty mx (eq.symm ▸ me)
  have zy : z ≠ y := fun eq => not_le.mpr (h.high f.blank) (eq ▸ g.low)
  have l := link_flip.mp (f.B.block.linked f.B.ne f.B.empty mx me)
  have avoid {u} (ux : u ≠ x) (uy : u ≠ y) (mu : P.miss u e ∨ P.miss u i) :
      ¬ P.link e i x u := fun g' =>
    (third ie.symm f.B.ne (.inr mx) (.inl me) mu l g').elim ux uy
  let R := P.change e i x
  have f' : Frame G R x y := f.transfer (fun _ _ => change_adj)
  have fc : Fixed P R c := changeFixed _ _ ec.symm ic.symm
  have g' : Test G R x k b z := by
    by_cases be : b = e
    · subst b
      refine ⟨g.low,?_⟩
      rcases g.event with ⟨m,a⟩ | ⟨ed,zx⟩
      · left
        refine ⟨?_,a⟩
        unfold R
        rwa [change_miss, if_neg (avoid kx ky (.inl m))]
      · right
        refine ⟨R.symm ?_,zx⟩
        unfold R
        rw [change_edge, if_neg (avoid zx zy (.inr mz))]
        exact P.symm ed
    · exact g.same (changeFixed _ _ be ib.symm)
  have ok (a' : R.edge y t c) : R.miss y i ∧ R.miss t i := by
    have et := (fc _ _).mp a'
    have tx : t ≠ x := fun q => f.B.empty ⟨_, P.symm (q ▸ et)⟩
    have ty := (adj_ne (P := P) (u := y) (v := t) ⟨_,et⟩).symm
    unfold R
    rw [change_miss, if_pos l, Equiv.swap_apply_right, change_miss, if_neg (avoid tx ty (.inr mt))]
    exact ⟨me,mt⟩
  obtain ⟨Q,F,M,Z,T⟩ := slide f' ((fc _ _).mpr ew) (r.same fc) ok ic g' kx ky ib zy
  refine ⟨Q,F,M,?_,T,?_⟩
  · intro j hj jc je
    have ji : j ≠ i := fun q => mx (q ▸ hj)
    exact (changeFixed _ _ je ji).trans (Z j jc ji)
  · intro bc hh
    apply (Z b bc ib.symm).miss.mpr
    by_cases be : b = e
    · subst b
      unfold R
      rwa [change_miss, if_pos (show P.link e i x x from .refl), Equiv.swap_apply_left]
    · exact (changeFixed _ _ be ib.symm).miss.mpr (hh.resolve_right be)

end
end V6.Graph.Chain
