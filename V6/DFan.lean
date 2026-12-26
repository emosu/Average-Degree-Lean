import V6.DBase
import V6.PrepTest
namespace V6.DCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}

theorem adj_cap (h : P.Blank x y) (adj : P.adj x v) : P.deg x y v ≤ D := by
  have vx := (adj_ne adj).symm
  have vy : v ≠ y := by rintro rfl; exact h.empty adj
  unfold Color.deg
  have eq : univ.filter (P.aug x y v) = univ.filter (P.adj v) := by
    ext w
    simp [aug,vx,vy]
  rw [eq]
  apply le_trans (b := (univ : Finset (Fin D)).card) _ (by simp)
  have g : ∀ w ∈ univ.filter (P.adj v), ∃ i, P.edge v w i := fun _ hw => (mem_filter.mp hw).2
  obtain ⟨k,_⟩ := adj
  let f := fun w => if hw : w ∈ univ.filter (P.adj v) then (g w hw).choose else k
  apply card_le_card_of_injOn f
  · exact fun _ _ => mem_univ _
  · intro w hw z hz e
    change w ∈ univ.filter (P.adj v) at hw
    change z ∈ univ.filter (P.adj v) at hz
    simp only [f,dif_pos hw,dif_pos hz] at e
    have a := (g w hw).choose_spec
    rw [e] at a
    exact P.det a (g z hz).choose_spec

theorem fan_stop (h : P.Blank x y) (adj : P.adj x v) (mv : P.Moves x y v Kᶜ)
    (off : Row.Off P Q x H) (dj : Disjoint K H) (tx : t ≠ x)
    (ei : Q.edge v t i) (it : i ∈ P.missing x) (mt : Q.miss t m) (mx : m ∈ P.missing x)
    (ih : i ∈ H) (mh : m ∈ H) : False := by
  obtain ⟨R,sr,em,ar⟩ := mv
  have br : R.Blank x v := ⟨adj_ne adj,em,fun B a => h.block B (fun r s => (a r s).trans (sr r s))⟩
  have part : SamePart H Q R := by
    intro u w
    have a : Part H Q u w ↔ Part H P u w := by
      constructor
      · rintro ⟨l,hl,el⟩
        obtain ⟨k,ek⟩ := (off.adj u w).mp ⟨_,el⟩
        refine ⟨k,?_,ek⟩
        by_contra no
        exact no (Q.uniq el ((off.keep _ _ _ no).mpr ek) ▸ hl)
      · rintro ⟨l,hl,el⟩
        obtain ⟨k,ek⟩ := (off.adj u w).mpr ⟨_,el⟩
        refine ⟨k,?_,ek⟩
        by_contra no
        exact no (P.uniq el ((off.keep _ _ _ no).mp ek) ▸ hl)
    have eq : Agree H P R := fun r s c hc => ar r s c (mem_compl.mpr (disjoint_right.mp dj hc))
    exact a.trans (eq.support u w)
  obtain ⟨T,same,ag⟩ := splice part
  have bt := br.transfer same
  have de : T.deg x v v = P.deg x y v := by
    have eq : T.aug x v v = P.aug x y v := by
      funext w
      rw [← sr,aug,aug,same]
    rw [Color.deg,Color.deg,eq]
  obtain ⟨l,ml⟩ := exists_miss_end bt.empty (de.le.trans (adj_cap h adj))
  have tt : T.miss x i := (ag.miss ih).mpr (fun ⟨w,r⟩ =>
    mem_missing.mp it ⟨w,(off.star _ _).mp r⟩)
  have mm : T.miss x m := (ag.miss mh).mpr (fun ⟨w,r⟩ =>
    mem_missing.mp mx ⟨w,(off.star _ _).mp r⟩)
  have et := (ag _ _ i ih).mpr ei
  exact tx ((reach_start.extend tt et).same reach_start bt.block bt.ne bt.empty
    ((ag.miss mh).mpr mt) mm ml)

end
end V6.DCount
