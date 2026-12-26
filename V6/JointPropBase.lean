import V6.JointOffer
import V6.JointKept
import V6.DFan

/-! Section 7. An inside edge admits no usable label. On an outside
edge two independent changes force a two-color path in the coloring
after the first change alone. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V] {D : ℕ} {P Q R : Color V D}
  {x y z t v : V} {i i' c δ δ' : Fin D} {H K J I : Finset (Fin D)}
  {j n : ℕ} {fixed : Bool}

theorem inside_stop (b : P.Blank x y) (adj : P.adj x v) (tx : t ≠ x) (vt : P.edge v t c)
    (m : Allowed P x y v fixed I j H) (ch : c ∉ H)
    (cx : c ∈ P.missing x) (ix : i ∈ P.missing x)
    (q : Off P Q x K) (ik : i ∈ K) (ck : c ∉ K) (hk : Disjoint H K)
    (mi : Q.miss t i) : False := by
  have eq : Q.edge v t c := (q.keep v t c ck).mpr vt
  have sub : K ⊆ insert c K := subset_insert _ _
  exact DCount.fan_stop b adj m.move (q.expand sub) (disjoint_insert_right.mpr ⟨ch,hk⟩)
    tx eq cx mi ix (mem_insert_self _ _) (sub ik)

omit [Fintype V] in
theorem link_kept (q : Off P Q x K) (ni : i ∉ K) (nc : c ∉ K) :
    Q.link i c x t ↔ P.link i c x t := by
  have e (u w) : Q.pair i c u w ↔ P.pair i c u w :=
    or_congr (q.keep _ _ _ ni) (q.keep _ _ _ nc)
  exact ⟨Relation.ReflTransGen.mono (fun u w => (e u w).mp),
    Relation.ReflTransGen.mono (fun u w => (e u w).mpr)⟩

omit [Fintype V] in
theorem extend_change (q : Off P Q x K) (ik : i ∈ K) (c : Fin D) :
    Off P (Q.sweep x i c) x (insert c K) := by
  have sub : K ⊆ insert c K := subset_insert _ _
  have p := (q.expand sub).join (Off.sweep Q x (sub ik) (mem_insert_self c K))
  rw [union_idempotent] at p
  exact p

theorem heavy_link (b : P.Blank x y) (adj : P.adj x v) (tx : t ≠ x) (vt : P.edge v t c)
    (m : Allowed P x y v fixed I j H) (ch : c ∉ H)
    (ix : i ∈ P.missing x) (ix' : i' ∈ P.missing x)
    (q : Off P Q x K) (ik : i ∈ K) (ck : c ∉ K) (hk : Disjoint H K)
    (r : Off P R x J) (ij : i' ∈ J) (cj : c ∉ J) (hj : Disjoint H J)
    (mj : R.miss t i') (kj : Disjoint K J) :
    Q.link i c x t := by
  obtain ⟨T,qt,rt⟩ := q.patch r kj
  have ii : i' ≠ i := by rintro rfl; exact disjoint_left.mp kj ik ij
  have ic : i' ≠ c := by rintro rfl; exact cj ij
  have mi := (rt.miss (disjoint_right.mp kj ij)).mpr mj
  have ctv := (qt.keep _ _ c cj).mpr ((q.keep _ _ c ck).mpr (P.symm vt))
  apply Classical.byContradiction
  intro nl
  have nt : ¬ T.link i c x t := fun h => nl ((link_kept qt (disjoint_left.mp kj ik) cj).mp h)
  have sw : (T.sweep x i c).edge v t i := by
    apply (T.sweep x i c).symm
    rw [sweep_edge,if_pos nt,Equiv.swap_apply_left]
    exact ctv
  have sm : (T.sweep x i c).miss t i' := by
    rw [sweep_miss,Equiv.swap_apply_of_ne_of_ne ii ic,ite_self]
    exact mi
  have oi : i ∈ K ∪ J := mem_union_left _ ik
  have off := extend_change (q.join qt) oi c
  have dis : Disjoint H (insert c (K ∪ J)) :=
    disjoint_insert_right.mpr ⟨ch,disjoint_union_right.mpr ⟨hk,hj⟩⟩
  exact DCount.fan_stop b adj m.move off dis tx sw ix sm ix'
    (mem_insert_of_mem oi) (mem_insert_of_mem (mem_union_right _ ij))

end
end V6.Joint
