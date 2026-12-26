import V6.LCount

namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a b c i j : Fin D} {Q : Space P x y} {r : Tag V D} {o : Obs P x y}


theorem Setup.in_card (h : Setup G P x y e) : (P.missing x).card = D - G.deg x + 1 := by
  rw [missing_card_start h.frame.B.empty ((h.frame.deg x).le.trans (h.crit.cap x)),h.frame.deg]

theorem Setup.out_card (h : Setup G P x y e) : (pal P x e)ᶜ.card = G.deg x - 2 := by
  have no : e ∉ P.missing x := fun he =>
    h.frame.B.block.disj h.frame.B.ne h.frame.B.empty (mem_missing.mp he) h.my
  rw [card_compl,Fintype.card_fin,pal,card_insert_of_not_mem no,h.in_card]
  have := h.crit.cap x
  omega

theorem Setup.min (h : Setup G P x y e) : 2 ≤ G.deg x := by
  have no : e ∉ P.missing x := fun he =>
    h.frame.B.block.disj h.frame.B.ne h.frame.B.empty (mem_missing.mp he) h.my
  have bound := card_le_univ (pal P x e)
  rw [Fintype.card_fin,pal,card_insert_of_not_mem no,h.in_card] at bound
  omega

theorem AtT.kpos (h : AtT G P x y e t) : 1 ≤ D - G.deg x - G.deg t := by
  have := h.low
  have := h.small
  omega

theorem AtT.other (h : AtT G P x y e t) (Q : Space P x y) :
    (Q.val.missing t)ᶜ.card = G.deg t := by
  rw [card_compl,Fintype.card_fin, missing_card_other h.xt.symm h.ty, (h.sample Q).deg]
  have := h.small
  omega

theorem AtT.many (h : AtT G P x y e t) (Q : Space P x y) :
    D - G.deg x - G.deg t + 1 ≤ (P.missing x ∩ Q.val.missing t).card := by
  have sub : P.missing x ⊆ (P.missing x ∩ Q.val.missing t) ∪ (Q.val.missing t)ᶜ := by
    intro i hi
    by_cases hi' : i ∈ Q.val.missing t
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,hi'⟩)
    · exact mem_union_right _ (mem_compl.mpr hi')
  have u := (card_le_card sub).trans (card_union_le _ _)
  rw [h.in_card,h.other] at u
  have := h.kpos
  omega

theorem AtT.more (h : AtT G P x y e t) (Q : Space P x y)
    (no : b ∉ P.missing x) (see : Q.val.sees t b) :
    D - G.deg x - G.deg t + 2 ≤ (P.missing x ∩ Q.val.missing t).card := by
  have sub : insert b (P.missing x) ⊆ (P.missing x ∩ Q.val.missing t) ∪ (Q.val.missing t)ᶜ := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_union_right _ (mem_compl.mpr fun he => mem_missing.mp he see)
    by_cases hi' : i ∈ Q.val.missing t
    · exact mem_union_left _ (mem_inter.mpr ⟨hi,hi'⟩)
    · exact mem_union_right _ (mem_compl.mpr hi')
  have u := (card_le_card sub).trans (card_union_le _ _)
  rw [card_insert_of_not_mem no,h.in_card,h.other] at u
  have := h.kpos
  omega

theorem Line.bc (l : Line Q t r) (h : AtT G P x y e t) : r.b ≠ r.c := by
  intro eq
  have u := Q.val.symm l.zw
  rw [eq] at u
  exact h.zt l (Q.val.det u l.wt)

omit [Fintype V] in
theorem Line.ext {s : Tag V D} (l : Line Q t r) (m : Line Q t s)
    (z : r.z = s.z) (w : r.w = s.w) : r = s := by
  have a := l.yz
  have b := l.zw
  have c := l.wt
  rw [z] at a
  rw [z,w] at b
  rw [w] at c
  have ea := Q.val.uniq a m.yz
  have eb := Q.val.uniq b m.zw
  have ec := Q.val.uniq c m.wt
  cases r; cases s; simp_all


end
end V6.LCount
