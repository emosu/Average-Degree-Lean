import V6.FanStep
import V6.ForcedPairs
namespace V6.Restore
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]
variable {G : Graph V} {S : Finset V} {R : Fin D → V → Finset (V × V)}
variable {ν β c i : Fin D} {B : Finset (Fin D)} {w : V}

def can (P : Color V D) (x t : V) (β : Fin D) (B : Finset (Fin D)) :=
  ∃ ν ∈ P.missing x \ B, ∃ Q : Color V D,
    (Q = P ∨ ∃ c ∈ P.missing t \ (P.missing x ∪ insert β B), Q = P.sweep x ν c) ∧
    Q.miss t ν ∧ ¬Q.link ν β x t

def eligible (P : Color V D) (x t : V) (β ν : Fin D) :=
  t ≠ x ∧ P.sees t β ∧ ν ∈ P.missing x ∧ P.miss t ν ∧ ¬P.link ν β x t

def bad (P : Color V D) (x t : V) (β ν : Fin D) :=
  eligible P x t β ν ∧ ∃ B : Finset (Fin D), B.card ≤ 100 ∧ ν ∈ B ∧ β ∉ B ∧ ¬ can P x t β B

omit [Fintype V] in
theorem direct (ht : eligible P x t β ν) (out : ν ∉ B) : can P x t β B :=
  ⟨ν,mem_sdiff.mpr ⟨ht.2.2.1,out⟩,P,.inl rfl,ht.2.2.2⟩

theorem bad_labels (P : Color V D) (x t : V) (β : Fin D) :
    (univ.filter (bad P x t β)).card ≤ 100 := by
  by_cases ex : ∃ ν, bad P x t β ν
  · obtain ⟨ν,_,B,bc,_,_,no⟩ := ex
    apply le_trans _ bc
    refine card_le_card fun i hi => ?_
    exact Classical.byContradiction fun ne => no (direct (mem_filter.mp hi).2.1 ne)
  · rw [filter_eq_empty_iff.mpr (fun ν _ h => ex ⟨ν,h⟩)]
    simp

theorem restored (h : P.Blank x y) (edge : P.edge t w β) (bout : β ∉ P.missing x) (ready : can P x t β B) :
    ∃ ν ∈ P.missing x \ B, ∃ Q : Space P x y, Q.val.edge t w ν ∧
      ∀ c ∈ B, c ≠ β → ∀ u v, Q.val.edge u v c ↔ P.edge u v c := by
  obtain ⟨i,hi,Q,pre,_,off⟩ := ready
  obtain ⟨im,ib⟩ := mem_sdiff.mp hi
  have ix := mem_missing.mp im
  have init : Q.edge t w β ∧ (∀ u v, Q.adj u v ↔ P.adj u v) ∧
      (∀ c, Q.miss x c ↔ P.miss x c) ∧ (∀ c, Q.miss y c ↔ P.miss y c) ∧
      ∀ c ∈ B, ∀ u v, Q.edge u v c ↔ P.edge u v c := by
    rcases pre with rfl | ⟨c,hc,rfl⟩
    · exact ⟨edge,fun _ _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
    have cb := (mem_sdiff.mp hc).2
    simp only [mem_union,mem_insert,not_or] at cb
    have bi : β ≠ i := fun e => bout (e.symm ▸ im)
    refine ⟨(sweep_fixed bi (Ne.symm cb.2.1)).mpr edge,fun _ _ => sweep_adj,
      fun _ => sweep_at_x,fun _ => sweep_at_y h.block h.ne h.empty ix,?_⟩
    exact fun j hj _ _ => sweep_fixed (fun eq => ib (eq ▸ hj)) (fun eq => cb.2.2 (eq ▸ hj))
  obtain ⟨ed,adj,mx,my,same⟩ := init
  have blank := h.transfer adj
  refine ⟨i,hi,⟨Q.sweep x i β,fun u v => sweep_adj.trans (adj u v),
    fun j => sweep_at_x.trans (mx j), fun j =>
      (sweep_at_y blank.block blank.ne blank.empty ((mx _).mpr ix)).trans (my j)⟩,?_,?_⟩
  · exact sweep_edge.mpr (by simp only [if_pos off,Equiv.swap_apply_left]; exact ed)
  · exact fun c hc ne u v =>
      (sweep_fixed (P:=Q) (x:=x) (i:=i) (c:=c) (fun eq => ib (eq ▸ hc)) ne).trans (same c hc u v)

end
end V6.Restore