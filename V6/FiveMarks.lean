import V6.FivePaths
import V6.ForcedWitness

/-! Pointwise bound for the type (1,1) triples of Section 3.3.
A priori the walks in this count may repeat vertices. -/
namespace V6.Five
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a : Fin D}

def type11 (G : Graph V) (P : Color V D) (x z : V) (e : Fin D) :=
  let K := insert e (P.missing x)
  (univ : Finset (V × V)).filter (fun wt =>
    x ≠ wt.2 ∧ 3 * G.deg wt.2 < D ∧
    (∃ b ∈ K, P.edge z wt.1 b) ∧ ∃ c ∈ K, P.edge wt.1 wt.2 c)

theorem low_not_adj (h : G.Critical D) (hx : 3 * G.deg x < D)
    (ht : 3 * G.deg t < D) (e : G.adj x t) : False := by
  have := h.val_degree e
  unfold Graph.p at this
  omega

theorem low_not_mark (h : G.Critical D) (hx : 3 * G.deg x < D)
    (f : Frame G P x y) (ht : 3 * G.deg t < D)
    (mt : t ∈ P.marks x y) : False := by
  obtain ⟨a,ma,ea⟩ := (mem_filter.mp mt).2
  have tx : t ≠ x := by rintro rfl; exact f.B.empty ⟨_,P.symm ea⟩
  have ty := (adj_ne (P := P) (u := y) (v := t) ⟨_,ea⟩).symm
  obtain ⟨j,mj⟩ := exists_miss_end f.B.empty ((f.deg y).le.trans (h.cap y))
  have dis : Disjoint (P.missing x) (P.missing t) := by
    apply disjoint_left.mpr
    intro i ix it
    exact tx ((reach_start.extend ma ea).same reach_start f.B.block f.B.ne f.B.empty
      (mem_missing.mp it) (mem_missing.mp ix) mj)
  have b := card_le_card (subset_univ (P.missing x ∪ P.missing t))
  rw [card_union_of_disjoint dis,card_univ,Fintype.card_fin,missing_card_other tx ty,
    missing_card_start f.B.empty ((f.deg x).le.trans (h.cap x)),f.deg,f.deg] at b
  omega

theorem type11_paths (h : G.Critical D) (hx : 3 * G.deg x < D)
    (f : Frame G P x y) (my : P.miss y e) (mz : z ∈ P.marks x y) :
    type11 G P x z e ⊆ paths G P (insert e (P.missing x)) x y z := by
  rintro ⟨w,t⟩ g
  obtain ⟨xt,low,zw,c,kc,ec⟩ := (mem_filter.mp g).2
  change x ≠ t at xt
  change 3 * G.deg t < D at low
  change P.edge w t c at ec
  have xw : x ≠ w := by
    rintro rfl
    exact low_not_adj h hx low (f.edge ec)
  have yw : y ≠ w := by
    rintro rfl
    rcases mem_insert.mp kc with ce | m
    · exact my ⟨_,ce ▸ ec⟩
    · exact low_not_mark h hx f low (mem_filter.mpr ⟨mem_univ _,c,mem_missing.mp m,ec⟩)
  have yt : y ≠ t := by
    rintro rfl
    exact low_not_adj h hx low f.blank
  have zt : z ≠ t := by
    rintro rfl
    exact low_not_mark h hx f low mz
  exact mem_filter.mpr ⟨mem_univ _,c,xw,yw,xt,yt,zt,zw,kc,ec,low⟩

theorem low11 (h : G.Critical D) (large : 34 ≤ D) (hx : 3 * G.deg x < D)
    (f : Frame G P x y) (my : P.miss y e) :
    ∑ z ∈ P.marks x y, (type11 G P x z e).card ≤ 5 * (D - G.deg x + 1) := by
  have step (z) (mz : z ∈ P.marks x y) : (type11 G P x z e).card ≤ 5 := by
    obtain ⟨a,ma,ea⟩ := (mem_filter.mp mz).2
    exact (card_le_card (type11_paths h hx f my mz)).trans (lemma_3_4 h large hx f my ea ma)
  have b := sum_le_card_nsmul _ _ 5 step
  rwa [smul_eq_mul,marks_card f.B,missing_card_start f.B.empty
    ((f.deg x).le.trans (h.cap x)),f.deg,Nat.mul_comm] at b

end
end V6.Five
