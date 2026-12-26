import V6.FailFourCommon
namespace V6.LastArms
open Color Row Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
  {x y z v u t : V} {e a i c ξ : Fin D} {j l : ℕ}
  {K J W F : Finset (Fin D)} {w r : Fin 4 → V} {b d : Fin 4 → Fin D}


open FailCover FailDraw
variable {H : Fin 4 → Finset (Fin D)}

theorem conflict (blank : P.Blank x y) (my : P.miss y e) (yz : P.edge y z a)
    (fw : P.witness x y z a e false (P.missing x) (P.missing x) (l+1) W)
    (sites : ∀ i j, i ≠ j → Arms.Sites x y z (w i) (w j) (r i) (r j))
    (sz : F.card ≤ 12) (hw : W.card ≤ 1) (large : 40 ≤ l) (aw : a ∉ W ∧ e ∉ W)
    (clean : Disjoint F (insert e (insert a W))) (off : Off P Q x F)
    (sj : 6 ≤ J.card) (sub : J ⊆ F ∩ P.missing x) (miss : ∀ j, ∀ c ∈ J, Q.miss (r j) c)
    (ok : ∀ i, (H i).card ≤ 2)
    (dj : ∀ i j, i ≠ j → Disjoint (H i) (H j))
    (free : ∀ i, Disjoint (H i) (F ∪ insert e (insert a W)))
    (go : ∀ i B, (B : Finset (Fin D)).card ≤ 90 → Disjoint (H i) B →
      ∃ K, Disjoint K B ∧ K.card ≤ 7 ∧ ∃ Q, Off P Q x K ∧
        ∃ b ∈ K, ∃ c ∈ K, P.miss x b ∧ P.miss x c ∧ Q.edge z (w i) b ∧ Q.edge (w i) (r i) c) :
    False := by
  have base : (F ∪ insert e (insert a W)).card ≤ 15 :=
    (card_union_le _ _).trans (by
      have := card_insert_le e (insert a W)
      have := card_insert_le a W
      omega)
  obtain ⟨f,ds,sep,small,hf⟩ := take_four H ok dj base free go
  choose g hg b hb d hd bx dx eb ed using hf
  let S := univ.biUnion f
  have le (i) : f i ⊆ S := fun _ hc => mem_biUnion.mpr ⟨i,mem_univ i,hc⟩
  have sf : Disjoint S (F ∪ insert e (insert a W)) := by
    refine disjoint_left.mpr fun c h => ?_
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (ds i) hi
  have ss : S.card ≤ 28 :=
    card_biUnion_le.trans ((sum_le_card_nsmul univ _ 7 fun i _ => small i).trans (by simp))
  obtain ⟨R,hr,agree⟩ := glue univ hg sep
  have sf' : Disjoint S F := sf.mono_right subset_union_left
  obtain ⟨T,rt,qt⟩ := hr.patch off sf'
  have change : Off P T x (S ∪ F) := hr.join rt
  have safe : Disjoint (S ∪ F) (insert e (insert a W)) :=
    disjoint_union_left.mpr ⟨sf.mono_right subset_union_right,clean⟩
  let U := insert e (insert a (S ∪ F))
  let K := insert e (insert a ((S ∪ F) ∩ P.missing x))
  have ka : a ∈ K := by simp [K]
  have ke : e ∈ K := by simp [K]
  have ta : a ∉ S ∪ F := disjoint_right.mp safe (by simp)
  have te : e ∉ S ∪ F := disjoint_right.mp safe (by simp)
  have tk : K ⊆ U := insert_subset_insert e (insert_subset_insert a inter_subset_left)
  have wide : Off P T x U :=
    ⟨change.adj,fun u v i hi => change.keep u v i (by
      intro h; exact hi (mem_insert_of_mem (mem_insert_of_mem h))),change.star⟩
  have sparse : Disjoint U W := by
    exact disjoint_insert_left.mpr ⟨aw.2, disjoint_insert_left.mpr ⟨aw.1,
      safe.mono_right (fun _ h => mem_insert_of_mem (mem_insert_of_mem h))⟩⟩
  have size : U.card ≤ 8+(l+1) := by
    have := card_insert_le e (insert a (S ∪ F))
    have := card_insert_le a (S ∪ F)
    have := card_union_le S F
    unfold U
    omega
  have cast (i) (c) (hc : c ∈ f i) : c ∈ S ∪ F := mem_union_left _ (le i hc)
  have preserve (i) (c) (hc : c ∈ f i) (u v) : (g i).edge u v c ↔ T.edge u v c :=
    (agree i (mem_univ i) u v c hc).trans
      (rt.keep u v c (disjoint_left.mp sf' (le i hc))).symm
  have kb (i) : b i ∈ K := mem_insert_of_mem (mem_insert_of_mem
    (mem_inter.mpr ⟨cast i _ (hb i),mem_missing.mpr (bx i)⟩))
  have kd (i) : d i ∈ K := mem_insert_of_mem (mem_insert_of_mem
    (mem_inter.mpr ⟨cast i _ (hd i),mem_missing.mpr (dx i)⟩))
  have nc {i j} (n : i ≠ j) {c d} (hc : c ∈ f i) (hd : d ∈ f j) : c ≠ d := by
    rintro rfl; exact disjoint_left.mp (sep i j n) hc hd
  have neq (i) : b i ≠ d i := by
    obtain ⟨j,ne⟩ := exists_ne i
    intro e
    exact (sites i j ne.symm).zt ((g i).det ((g i).symm (eb i)) (e.symm ▸ ed i))
  have na {c} (h : c ∈ S ∪ F) : a ≠ c := by rintro rfl; exact ta h
  have jsub {c} (h : c ∈ J) : c ∈ F := (mem_inter.mp (sub h)).1
  have jj {c} (h : c ∈ J) : c ∈ S ∪ F := mem_union_right _ (jsub h)
  refine four_end (w := w) (r := r) (b := b) (d := d) blank fw wide
    ((change.miss te).mpr my) tk ke ka ?_ sparse size
    ⟨sites,?_,(change.keep y z a ta).mpr yz,
      fun i => (preserve i _ (hb i) _ _).mp (eb i),
      fun i => (preserve i _ (hd i) _ _).mp (ed i),sj,?_,
      fun i c h => (qt.miss (disjoint_right.mp sf' (jsub h))).mpr (miss i c h),
      fun h => ta (jj h),fun h => te (jj h),
      fun i h => disjoint_left.mp sf' (le i (hb i)) (jsub h),
      fun i h => disjoint_left.mp sf' (le i (hd i)) (jsub h)⟩
  · intro c hc ca ce
    exact mem_missing.mp (mem_inter.mp ((mem_insert.mp
      ((mem_insert.mp hc).resolve_left ce)).resolve_left ca)).2
  · intro i j n
    exact ⟨ka,kb i,kb j,kd i,kd j,na (cast i _ (hb i)),na (cast j _ (hb j)),
      na (cast i _ (hd i)),na (cast j _ (hd j)),nc n (hb i) (hb j),neq i,
      nc n (hb i) (hd j),nc n.symm (hb j) (hd i),neq j,nc n (hd i) (hd j)⟩
  · intro c hc
    exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨jj hc,(mem_inter.mp (sub hc)).2⟩))

end
end V6.LastArms