import V6.LTrials

/-! The interchange of the last color with a missing inside color.
Its inverse uses only the new coloring, the triple and the old last color. -/
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a b c i j : Fin D} {Q : Space P x y} {r : Tag V D} {o : Obs P x y}

variable {U : Finset (Obs P x y)}

def flipLast (h : AtT G P x y e t) (p : Obs P x y × Fin D) : Obs P x y × Fin D :=
  let Q := p.1.1
  let r := p.1.2
  let i := p.2
  let A := if hi : P.miss x i then step h.frame.B hi r.c Q else Q
  ((A,{r with c := i}),r.c)

def restoreLast (h : AtT G P x y e t) (p : Obs P x y × Fin D) : Obs P x y × Fin D :=
  let Q := p.1.1
  let r := p.1.2
  let A := if hi : P.miss x r.c then step h.frame.B hi p.2 Q else Q
  ((A,{r with c := p.2}),r.c)

theorem last_inv (h : AtT G P x y e t) (r : Obs P x y × Fin D) :
    restoreLast h (flipLast h r) = r := by
  rcases r with ⟨⟨Q,z,w,a,b,c⟩,i⟩
  by_cases hi : P.miss x i
  · have u := step_inv h.frame.B hi c Q
    simp [flipLast,restoreLast,hi,u]
  · simp [flipLast,restoreLast,hi]

theorem last_image (h : AtT G P x y e t)
    (l : Line Q t r) (hc : r.c ∉ pal P x e)
    (hi : i ∈ P.missing x) (ia : i ≠ r.a) (ib : i ≠ r.b)
    (away : ¬ Q.val.link i r.c x t) :
    Line (flipLast h ((Q,r),i)).1.1 t (flipLast h ((Q,r),i)).1.2 := by
  have ac : r.a ≠ r.c := fun eq => hc (mem_insert_of_mem (eq ▸ l.inside))
  have mi := mem_missing.mp hi
  have wt : (Q.val.sweep x i r.c).edge r.w t i := by
    apply Color.symm
    rw [sweep_edge,if_pos away,Equiv.swap_apply_left]
    exact Q.val.symm l.wt
  simp only [flipLast,dif_pos mi]
  exact ⟨l.inside,(sweep_fixed ia.symm ac).mpr l.yz,
    (sweep_fixed ib.symm (l.bc h)).mpr l.zw,wt⟩

/-- Use the same map with or without a restriction on the penultimate color. -/
theorem upperHits (h : AtT G P x y e t) (B : Fin D → Prop)
    (hu : ∀ o ∈ U, Line o.1 t o.2 ∧ o.2.c ∉ pal P x e ∧ B o.2.b) :
    (hits t U).card ≤
      (rows P x y t (fun o => B o.2.b ∧ o.2.c ∈ pal P x e)).card * (G.deg x - 2) := by
  rw [← h.out_card,← card_product]
  apply card_le_card_of_injOn (flipLast h)
  · rintro ⟨⟨Q,r⟩,i⟩ hp
    obtain ⟨m,away⟩ := mem_filter.mp hp
    obtain ⟨o,hi,_,ia,ib⟩ := mem_trial.mp m
    obtain ⟨l,hc,hb⟩ := hu _ o
    exact mem_product.mpr ⟨mem_rows.mpr ⟨last_image h l hc hi ia ib away,hb,mem_insert_of_mem hi⟩,
      mem_compl.mpr hc⟩
  · exact (show Function.LeftInverse (restoreLast h) (flipLast h) from last_inv h).injective.injOn

theorem lowBy (h : AtT G P x y e t) (B : Fin D → Prop) :
    (D - G.deg x - G.deg t) * (rows P x y t (fun o => B o.2.b ∧ o.2.c ∉ pal P x e)).card ≤
    (rows P x y t (fun o => B o.2.b ∧ o.2.c ∈ pal P x e)).card * (G.deg x - 2) +
      (Cset P x y e t).card * (D - G.deg x + 1) := by
  let S := rows P x y t (fun o => B o.2.b ∧ o.2.c ∉ pal P x e)
  have base (o) (m : o ∈ S) : Line o.1 t o.2 ∧ o.2.c ∉ pal P x e :=
    ⟨(mem_rows.mp m).1,(mem_rows.mp m).2.2⟩
  have lb := lowerTrials h base
  have ub := upperHits (U := S) h B (fun o m =>
    ⟨(base o m).1,(base o m).2,(mem_rows.mp m).2.1⟩)
  have rb := rejected_bound h base
  have both : (rejected t S).card + (hits t S).card = (trials t S).card :=
    filter_card_add_filter_neg_card_eq_card (fun p : Obs P x y × Fin D => p.1.1.val.link p.2 p.1.2.c x t)
  rw [← both,add_comm] at lb
  exact lb.trans (Nat.add_le_add ub rb)

theorem low10_only (h : AtT G P x y e t) :
    (D - G.deg x - G.deg t) * (N10 P x y e t).card ≤
    (N11 P x y e t).card * (G.deg x - 2) + (Cset P x y e t).card * (D - G.deg x + 1) :=
  lowBy h (fun b => b ∈ pal P x e)

theorem split_count (R : Obs P x y → Prop) (t : V) (E : Obs P x y → Prop) :
    (rows P x y t (fun o => R o ∧ E o)).card +
    (rows P x y t (fun o => ¬ R o ∧ E o)).card = (rows P x y t E).card := by
  have u := filter_card_add_filter_neg_card_eq_card (s := rows P x y t E) R
  unfold rows at *
  simp only [filter_filter] at u
  simp only [and_assoc,and_left_comm,and_comm] at u ⊢
  exact u

theorem low10 (h : AtT G P x y e t) :
    (D - G.deg x - G.deg t) * ((N10 P x y e t).card + (N00 P x y e t).card) ≤
    ((N11 P x y e t).card + (N01 P x y e t).card) * (G.deg x - 2) +
      (Cset P x y e t).card * (D - G.deg x + 1) := by
  unfold N10 N00 N11 N01
  rw [split_count (fun o => o.2.b ∈ pal P x e),split_count (fun o => o.2.b ∈ pal P x e)]
  simpa only [true_and] using lowBy h (fun _ => True)


end
end V6.LCount
