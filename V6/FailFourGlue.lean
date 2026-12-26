import V6.FailFourEnd
namespace V6.LastArms
open Color Row Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
  {x y z v u t : V} {e a i c ξ : Fin D} {j l : ℕ}
  {K J W F : Finset (Fin D)} {w r : Fin 4 → V} {b d : Fin 4 → Fin D}


omit [Fintype V] in
theorem glue {I : Type} (s : Finset I) {f : I → Finset (Fin D)} {g : I → Color V D}
    (off : ∀ i, Off P (g i) x (f i))
    (dj : ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    ∃ Q, Off P Q x (s.biUnion f) ∧ ∀ i ∈ s, Agree (f i) (g i) Q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨P,⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩,by simp⟩
  | @insert a s na ih =>
    obtain ⟨Q,sq,ok⟩ := ih
    have ds : Disjoint (f a) (s.biUnion f) := by
      refine disjoint_left.mpr fun c h t => ?_
      obtain ⟨i,hi,ci⟩ := mem_biUnion.mp t
      exact disjoint_left.mp (dj a i (by rintro rfl; exact na hi)) h ci
    obtain ⟨T,ga,qt⟩ := (off a).patch sq ds
    rw [show (insert a s).biUnion f = f a ∪ s.biUnion f by ext c; simp]
    refine ⟨T,(off a).join ga,?_⟩
    intro i hi u v c hc
    rcases mem_insert.mp hi with rfl | hi
    · exact (ga.keep u v c (disjoint_left.mp ds hc)).symm
    · exact (ok i hi u v c hc).trans (qt.keep u v c
        (disjoint_right.mp ds (mem_biUnion.mpr ⟨i,hi,hc⟩))).symm

omit [Fintype V] in
theorem take_four (H : Fin 4 → Finset (Fin D)) (ok : ∀ i, (H i).card ≤ 2)
    (dj : ∀ i j, i ≠ j → Disjoint (H i) (H j)) (base : F.card ≤ 15)
    (free : ∀ i, Disjoint (H i) F)
    (go : ∀ i B, (B : Finset (Fin D)).card ≤ 90 → Disjoint (H i) B →
      ∃ K, Disjoint K B ∧ K.card ≤ 7 ∧ ∃ Q, Off P Q x K ∧
        ∃ b ∈ K, ∃ c ∈ K, P.miss x b ∧ P.miss x c ∧ Q.edge z (w i) b ∧ Q.edge (w i) (r i) c) :
    ∃ f : Fin 4 → Finset (Fin D), (∀ i, Disjoint (f i) F) ∧
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ (∀ i, (f i).card ≤ 7) ∧
    ∀ i, ∃ Q, Off P Q x (f i) ∧ ∃ b ∈ f i, ∃ c ∈ f i,
      P.miss x b ∧ P.miss x c ∧ Q.edge z (w i) b ∧ Q.edge (w i) (r i) c := by
  let R (i : Fin 4) (K : Finset (Fin D)) := ∃ Q, Off P Q x K ∧ ∃ b ∈ K, ∃ c ∈ K,
      P.miss x b ∧ P.miss x c ∧ Q.edge z (w i) b ∧ Q.edge (w i) (r i) c
  have aux (s : Finset (Fin 4)) : ∃ f : Fin 4 → Finset (Fin D),
      (∀ i ∈ s, Disjoint (f i) F ∧ (f i).card ≤ 7 ∧ R i (f i) ∧
        ∀ j, i ≠ j → Disjoint (f i) (H j)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
    | @insert a s na ih =>
      obtain ⟨f,h,d⟩ := ih
      let U := univ.erase a
      let B := (F ∪ U.biUnion H) ∪ s.biUnion f
      have bound : B.card ≤ 90 := by
        have hu : (U.biUnion H).card ≤ U.card * 2 :=
          card_biUnion_le.trans ((sum_le_card_nsmul U _ 2 fun i _ => ok i).trans_eq (by simp))
        have hs : (s.biUnion f).card ≤ s.card * 7 :=
          card_biUnion_le.trans ((sum_le_card_nsmul s _ 7 fun i hi => (h i hi).2.1).trans_eq (by simp))
        have ns : s.card ≤ 4 := by simpa using card_le_univ s
        have nu : U.card ≤ 4 := by simpa using card_le_univ U
        exact (card_union_le _ _).trans (by have := card_union_le F (U.biUnion H); omega)
      have clean : Disjoint (H a) B := by
        refine disjoint_left.mpr fun c hc hB => ?_
        rcases mem_union.mp hB with hB|hB
        · rcases mem_union.mp hB with hB|hB
          · exact disjoint_left.mp (free a) hc hB
          obtain ⟨j,hj,cj⟩ := mem_biUnion.mp hB
          exact disjoint_left.mp (dj a j (mem_erase.mp hj).1.symm) hc cj
        obtain ⟨i,hi,ci⟩ := mem_biUnion.mp hB
        exact disjoint_left.mp ((h i hi).2.2.2 a (by rintro rfl; exact na hi)) ci hc
      obtain ⟨K,dk,bk,rk⟩ := go a B bound clean
      have ks (i) (hi : i ∈ s) : Disjoint K (f i) :=
        dk.mono_right fun c hc => mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hc⟩)
      have eq (i) (hi : i ∈ s) : Function.update f a K i = f i :=
        Function.update_of_ne (by rintro rfl; exact na hi) _ _
      refine ⟨Function.update f a K,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · rw [Function.update_self]
          exact ⟨dk.mono_right (fun _ hc => mem_union_left _ (mem_union_left _ hc)),bk,rk,
            fun j ne => dk.mono_right fun _ hc => mem_union_left _ (mem_union_right _
              (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨ne.symm,mem_univ j⟩,hc⟩))⟩
        rw [eq i hi]
        exact h i hi
      · intro i hi j hj n
        rcases mem_insert.mp hi with hi'|hi'
        · subst i
          have js := (mem_insert.mp hj).resolve_left n.symm
          rw [Function.update_self,eq j js]; exact ks j js
        rcases mem_insert.mp hj with hj'|hj'
        · subst j
          rw [Function.update_self,eq i hi']; exact (ks i hi').symm
        rw [eq i hi',eq j hj']; exact d i hi' j hj' n
  obtain ⟨f,h,d⟩ := aux univ
  simp only [mem_univ, forall_true_left] at h d
  exact ⟨f,fun i => (h i).1,d,fun i => (h i).2.1,fun i => (h i).2.2.1⟩

end
end V6.LastArms