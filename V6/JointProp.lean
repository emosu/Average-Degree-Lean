import V6.JointPropBase

/-! Propagation from a heavy edge. The first change alone leaves every
original c-absence on a component distinct from the one through x. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V] {D : ℕ} {P Q R : Color V D}
  {x y z t v : V} {i i' c δ δ' : Fin D} {H K J I : Finset (Fin D)}
  {j n : ℕ} {fixed : Bool}

theorem propagate (b : P.Blank x y) (tx : t ≠ x) (ty : t ≠ y) (vt : P.edge v t c)
    (cx : c ∉ P.missing x) (ix : i ∈ P.missing x)
    (q : Off P Q x K) (ik : i ∈ K) (ck : c ∉ K) (mi : Q.miss t i)
    (link : Q.link i c x t) :
    Q.endpoint x i c = some t ∧ ¬ P.miss y c ∧
    Off P (Q.sweep x i c) x (insert c K) ∧ ∀ z, P.miss z c → (Q.sweep x i c).miss z i := by
  have xi : Q.miss x i := fun ⟨w,ew⟩ => mem_missing.mp ix ⟨_,(q.star w i).mp ew⟩
  have xc : ¬ Q.miss x c := fun mc =>
    cx (mem_missing.mpr fun ⟨w,ew⟩ => mc ⟨_,(q.star w c).mpr ew⟩)
  have ic : i ≠ c := by rintro rfl; contradiction
  have endpoint : Q.endpoint x i c = some t := endpoint_of xi xc ⟨tx,link,.inl mi⟩
  have yc : ¬ P.miss y c := by
    intro my
    have yc' := (q.miss ck).mpr my
    have bq := b.transfer q.adj
    have xy := bq.block.linked bq.ne bq.empty xi yc'
    exact (third ic bq.ne (.inl xi) (.inr yc') (.inl mi) xy link).elim tx ty
  refine ⟨endpoint,yc,extend_change q ik c,?_⟩
  intro z mz
  have zc := (q.miss ck).mpr mz
  have zx : z ≠ x := by rintro rfl; exact xc zc
  have zt : z ≠ t := by rintro rfl; exact mz ⟨_,P.symm vt⟩
  have no : ¬ Q.link i c x z :=
    fun l => (third ic tx.symm (.inl xi) (.inl mi) (.inr zc) link l).elim zx zt
  exact (off_path no).2.mpr zc

theorem heavy_result (b : P.Blank x y) (adj : P.adj x v) (tx : t ≠ x)
    (ty : t ≠ y) (vt : P.edge v t c)
    (m : Allowed P x y v fixed I j H) (ch : c ∉ H) (cx : c ∉ P.missing x)
    (ix : i ∈ P.missing x) (ix' : i' ∈ P.missing x)
    (q : Off P Q x K) (ik : i ∈ K) (ck : c ∉ K) (hk : Disjoint H K)
    (mi : Q.miss t i)
    (r : Off P R x J) (ij : i' ∈ J) (cj : c ∉ J) (hj : Disjoint H J)
    (mj : R.miss t i') (kj : Disjoint K J) :
    Q.endpoint x i c = some t ∧ ¬ P.miss y c ∧
    Off P (Q.sweep x i c) x (insert c K) ∧ ∀ z, P.miss z c → (Q.sweep x i c).miss z i :=
  propagate b tx ty vt cx ix q ik ck mi
    (heavy_link b adj tx vt m ch ix ix' q ik ck hk r ij cj hj mj kj)

end
end V6.Joint
