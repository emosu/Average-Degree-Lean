import V6.Splice
namespace V6.Color
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {D : ℕ} {P Q R : Color V D} {x y w t v u r s : V}
    {i j k c a b : Fin D} {S : Finset (Fin D)}


/-- Recolor the original graph leaving xw blank, fixing all classes in S. -/
def Moves (P : Color V D) (x y w : V) (S : Finset (Fin D)) : Prop :=
  ∃ Q : Color V D, (∀ r s, Q.aug x w r s ↔ P.aug x y r s) ∧
    ¬ Q.adj x w ∧ Agree S P Q

variable [Fintype V]
theorem Moves.get (h : Blank P x y) (hd : P.deg x y w ≤ D)
    (mv : P.Moves x y w S) :
    ∃ Q : Color V D, Blank Q x w ∧ Agree S P Q ∧ ∃ e, Q.miss w e := by
  obtain ⟨Q,ha,he,hq⟩ := mv
  have hw : x ≠ w := by
    intro eq
    have hh := (ha x w).mp (Or.inr (.inl ⟨rfl,rfl⟩))
    subst w
    rcases hh with ⟨_,a⟩ | ⟨_,g⟩ | ⟨_,g⟩
    · exact P.loop a
    · exact h.ne g
    · exact h.ne g
  have de : Q.deg x w w = P.deg x y w := by
    unfold deg
    rw [show Q.aug x w w = P.aug x y w from funext fun r => propext (ha w r)]
  refine ⟨Q,⟨hw,he,?_⟩,hq,exists_miss_end he (de.le.trans hd)⟩
  exact fun R a => h.block R (fun r s => (a r s).trans (ha r s))

theorem switch_out (e : P.edge w t c) (h : P.miss w i) (g : P.miss t i)
    (hi : i ∉ S) :
    ∃ Q : Color V D, (∀ r s, Q.adj r s ↔ P.adj r s) ∧ Agree S Q (P.cut w t) := by
  have hn : ¬ (P.cut w t).adj w t := fun a => (cut_adj.mp a).2 (.inl ⟨rfl,rfl⟩)
  have hw : (P.cut w t).miss w i := fun ⟨v,f,_⟩ => h ⟨v,f⟩
  have ht : (P.cut w t).miss t i := fun ⟨v,f,_⟩ => g ⟨v,f⟩
  refine ⟨fill (adj_ne ⟨c,e⟩) hn hw ht,?_,?_⟩
  · intro r s
    rw [fill_adj,aug,cut_adj]
    constructor
    · rintro (a|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact a.1
      · exact ⟨_,e⟩
      · exact ⟨_,P.symm e⟩
    · intro a
      by_cases sub : r = w ∧ s = t ∨ s = w ∧ r = t
      · exact .inr sub
      · exact .inl ⟨a,sub⟩
  · intro r s j hj
    constructor
    · rintro (a|⟨_,rfl⟩)
      · exact a
      · exact (hi hj).elim
    · exact fun a => .inl a

/-- The first move makes the c-edge removable on the protected three colors. -/
theorem isolate (h : Blank P x y) (hd : P.deg x y w ≤ D)
    (mv : P.Moves x y w (insert i S)) (htx : t ≠ x)
    (he : P.edge w t c) (hm : P.miss t i) (hi : i ∉ S)
    (hc : c ∈ S) (hx : P.miss x i) (hs : ∀ j ∈ S, j ≠ c → P.miss x j) :
    ∃ Q : Color V D, Blank Q x w ∧ Agree S Q (P.cut w t) := by
  obtain ⟨Q,bq,ha,f,hf⟩ := mv.get h hd
  have hx' : Q.miss x i := (ha.miss (mem_insert_self _ _)).mp hx
  have he' := (ha w t c (mem_insert_of_mem hc)).mp he
  have hfi : f ≠ i := by rintro rfl; exact bq.block.disj bq.ne bq.empty hx' hf
  have hfS : f ∉ S := by
    intro hf'
    by_cases hh : f = c
    · subst f; exact hf ⟨_, he'⟩
    exact bq.block.disj bq.ne bq.empty
      ((ha.miss (mem_insert_of_mem hf')).mp (hs _ hf' hh)) hf
  have hl : Q.link f i x w := link_flip.mp (bq.block.linked bq.ne bq.empty hx' hf)
  let R := Q.change f i x
  have hm' : Q.miss t i := (ha.miss (mem_insert_self _ _)).mp hm
  have ht : R.miss t i := Row.step_preserves hfi bq.ne hx' hf hl htx.symm
    (adj_ne ⟨c,he⟩) hm'
  have hw : R.miss w i := by
    unfold R
    rwa [change_miss, if_pos hl, Equiv.swap_apply_right]
  have hr : Agree S R P := by
    intro r s a has
    have ha1 : a ≠ f := by rintro rfl; exact hfS has
    have ha2 : a ≠ i := by rintro rfl; exact hi has
    unfold R
    rw [change_edge, Equiv.swap_apply_of_ne_of_ne ha1 ha2, ite_self]
    exact (ha r s a (mem_insert_of_mem has)).symm
  obtain ⟨T,ht',hs'⟩ := switch_out ((hr w t c hc).mpr he) hw ht hi
  exact ⟨T,(bq.transfer (Q := R) (fun _ _ => change_adj)).transfer ht',hs'.trans hr.cut⟩

theorem order_cut (h : (P.cut w t).link c k x w) :
    (P.cut w t).link c k x v ∨ (P.cut v u).link c k x w := by
  by_cases hv : (P.cut w t).link c k x v
  · exact .inl hv
  right
  suffices hh : ∀ z, (P.cut w t).link c k x z → (P.cut v u).link c k x z from hh _ h
  intro z h
  induction h with
  | refl => exact .refl
  | @tail r s a e ih =>
    have hn : ¬ (r = v ∧ s = u ∨ s = v ∧ r = u) := by
      rintro (⟨rfl,_⟩ | ⟨rfl,_⟩)
      · exact hv a
      · exact hv (a.tail e)
    exact ih.tail (e.imp (fun l => ⟨l.1,hn⟩) (fun l => ⟨l.1,hn⟩))

end
end V6.Color
