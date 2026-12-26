import V6.LJMap

/-! The J inequality in Lemma 3.5. Switching off x keeps the mark and
the last edge fixed. Only the middle edge distinguishes the two types
of successful images. -/
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {Q : Space P x y} {a e b i : Fin D}

namespace JMap

theorem assign (h : AtT G P x y e t) {u : Test P x y}
    (hu : u ∈ src P x y e t) :
    ∃ s ∈ dest G P x y e t, recovers u s := by
  rcases u with ⟨⟨Q,r⟩,i⟩
  obtain ⟨hj,hi⟩ := mem_sigma.mp hu
  obtain ⟨jin,nin⟩ := mem_sdiff.mp hj
  obtain ⟨n,ca⟩ := mem_filter.mp jin
  obtain ⟨l,bo,cc⟩ := mem_rows.mp n
  obtain ⟨ia,ii⟩ := mem_erase.mp hi
  obtain ⟨ix,it⟩ := mem_inter.mp ii
  have see : ¬ Q.val.miss t r.b := fun ht => nin (mem_filter.mpr ⟨jin,ht⟩)
  have m := mem_missing.mp it
  by_cases xt : Q.val.link i r.b x t
  · refine ⟨.inl ((Q,r.b,i),r.w), inl_mem_disjSum.mpr (mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,bo,mem_filter.mpr ⟨ix,m,xt⟩⟩,
        Graph.mem_N.mpr ((h.sample Q).edge (Q.val.symm l.wt))⟩),rfl,rfl,rfl,rfl⟩
  let R := step h.frame.B (mem_missing.mp ix) r.b Q
  have sw : R.val = Q.val.sweep x i r.b := rfl
  have back : Q.val = R.val.sweep x i r.b := sweep_twice.symm
  have ab : r.a ≠ r.b := fun eq => bo (mem_insert_of_mem (eq ▸ l.inside))
  have ci : r.c ≠ i := by intro eq; exact m ⟨r.w,Q.val.symm (eq ▸ l.wt)⟩
  have cb : r.c ≠ r.b := (l.bc h).symm
  have yz : R.val.edge y r.z r.a := (sweep_fixed ia.symm ab).mpr l.yz
  have wt : R.val.edge r.w t r.c := (sweep_fixed ci cb).mpr l.wt
  by_cases xz : Q.val.link i r.b x r.z
  · have zw : R.val.edge r.z r.w r.b := by
      rw [sw,sweep_edge,if_neg (not_not.mpr xz)]
      exact l.zw
    have nl : Line R t r := ⟨l.inside,yz,zw,wt⟩
    have mb : R.val.miss t r.b := by
      rw [sw,sweep_miss,if_pos xt,Equiv.swap_apply_right]
      exact m
    have si : i ∈ (R.val.missing t)ᶜ := by
      rw [mem_compl,mem_missing,sw,sweep_miss,if_pos xt,Equiv.swap_apply_left]
      exact see
    have oi : (R,r) ∈ Iset P x y e t :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_rows.mpr ⟨nl,bo,cc⟩,ca⟩,mb⟩
    exact ⟨.inr (.inr ⟨(R,r),i⟩),inr_mem_disjSum.mpr
      (inr_mem_disjSum.mpr (mem_sigma.mpr ⟨oi,si⟩)),back,rfl,rfl⟩
  · have zw : R.val.edge r.z r.w i := by
      rw [sw,sweep_edge,if_pos xz,Equiv.swap_apply_left]
      exact l.zw
    have nl : Line R t (fresh r i) := ⟨l.inside,yz,zw,wt⟩
    have oi : (R,fresh r i) ∈ N11 P x y e t :=
      mem_rows.mpr ⟨nl,mem_insert_of_mem ix,cc⟩
    exact ⟨.inr (.inl ((R,fresh r i),r.b)),inr_mem_disjSum.mpr
      (inl_mem_disjSum.mpr (mem_product.mpr ⟨oi,mem_compl.mpr bo⟩)),back,rfl,rfl⟩

end JMap
open JMap

theorem lowJ (h : AtT G P x y e t) :
    (D-G.deg x-G.deg t)*(Jset P x y e t).card ≤
      (D-G.deg x-G.deg t+G.deg t)*(Iset P x y e t).card +
      (G.deg x-2)*(N11 P x y e t).card + G.deg t*(Cset P x y e t).card := by
  have bd : (src P x y e t).card ≤ (dest G P x y e t).card := by
    let mapJ : Test P x y → Code P x y :=
      fun u => if hu : u ∈ src P x y e t then (assign h hu).choose else .inr (.inr u)
    have ok (u) (hu : u ∈ src P x y e t) :
        mapJ u ∈ dest G P x y e t ∧ recovers u (mapJ u) := by
      simp only [mapJ,dif_pos hu]
      exact (assign h hu).choose_spec
    apply card_le_card_of_injOn mapJ (fun u hu => (ok u hu).1)
    intro u hu v hv eq
    have pv := (ok v hv).2
    rw [← eq] at pv
    exact JMap.unique hu hv (ok u hu).2 pv
  rw [dest_card h] at bd
  have lt := (src_card h).trans bd
  have sub : Iset P x y e t ⊆ Jset P x y e t := filter_subset _ _
  have k := congrArg (fun n => (D-G.deg x-G.deg t)*n) (card_sdiff_add_card_eq_card sub)
  dsimp only at k
  rw [Nat.mul_add] at k
  rw [Nat.add_mul]
  omega

end
end V6.LCount
