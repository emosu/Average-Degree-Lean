import V6.PatchPrep
import V6.RowPlus

/-! Two complete preparations and two single conversions with disjoint
palettes force an admissible move, even after an independent opening. -/
namespace V6.Row
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P Q R B : Color V D}
    {L : Sites V} {a b e d d' : Fin D}
    {F I O H K A A₁ A₂ A₃ A₄ J₁ J₂ J₃ J₄ : Finset (Fin D)}

theorem Stage.weaken {x : V} {m n : ℕ} (h : Stage P Q x A H I O m n)
    (f : F ⊆ H) : Stage P Q x A F I O m n :=
  ⟨h.off,h.inside,h.outside,h.avoidI.mono_right f,h.avoidO.mono_right f,h.ic,h.oc⟩

private theorem free_of_other {x : V} {i : Fin D}
    (u : Stage P Q x A H A₁ J₁ 3 3) (v : Stage P R x A H A₂ J₂ 3 3)
    (da : Disjoint A₁ A₂) (kh : K ⊆ H) (hi : i ∈ K ∪ A₁) : i ∉ A₂ ∪ J₂ := by
  rcases mem_union.mp hi with k|h
  · exact disjoint_left.mp v.sep.symm (kh k)
  · exact fun g => (mem_union.mp g).elim (disjoint_left.mp da h)
      (disjoint_left.mp v.outside.symm (u.inside h))

theorem patch_row [Fintype V] (o : Opened P B L F I O a e b)
    (ot : ∀ c, P.edge L.w L.t c → B.edge L.w L.t c)
    (ou : ∀ c, P.edge L.w L.u c → B.edge L.w L.u c)
    (hu : Full P L.x L.w L.t (shield F I O a e) (insert e (insert a I)) A₁ J₁)
    (hv : Single P B L.x L.t d (shield F I O a e) (insert e (insert a I)) A₂ J₂)
    (hw : Full P L.x L.w L.u (shield F I O a e) (insert e (insert a I)) A₃ J₃)
    (hz : Single P B L.x L.u d' (shield F I O a e) (insert e (insert a I)) A₄ J₄)
    (dd : d ≠ d') (da : Disjoint A₁ A₂) (db : Disjoint A₃ A₄)
    (dc : Disjoint (A₁ ∪ A₂) (A₃ ∪ A₄)) (dj : Disjoint J₁ J₂) (dk : Disjoint J₃ J₄)
    (dl : Disjoint (J₁ ∪ J₂) (J₃ ∪ J₄)) :
    ¬ P.miss L.x a ∧ ∃ v, P.edge L.x v a ∧ LimitedPlus P L.x L.y v F a e := by
  let K := insert e (insert a I)
  let H := shield F I O a e
  let S := A₁ ∪ A₂
  let S' := A₃ ∪ A₄
  let M := insert e (insert a (I ∪ S ∪ S'))
  have kh : K ⊆ H := shield_sub
  have km : K ⊆ M := by
    intro j hj
    simp only [K,M,mem_insert,mem_union] at hj ⊢
    tauto
  have sm : K ∪ S ⊆ M := union_subset km
    (fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_union_right _ h))))
  have sm' : K ∪ S' ⊆ M := union_subset km
    (fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h)))
  obtain ⟨Q,u,⟨c,hc,ec⟩,T,ct,ts⟩ := prep_both o ot hu hv da dj
  obtain ⟨R,v,⟨f,hf,ef⟩,U,cu,us⟩ := prep_both o ou hw hz db dk
  obtain ⟨G,qg,rg⟩ := u.patch v dc dl
  have bg := (u.join qg).off
  have keep {i} (hi : i ∈ K) : i ∉ (S ∪ S') ∪ ((J₁ ∪ J₂) ∪ (J₃ ∪ J₄)) :=
    disjoint_left.mp (u.join qg).sep.symm (kh hi)
  have em : e ∈ K := mem_insert_self _ _
  have am : a ∈ K := mem_insert_of_mem (mem_insert_self _ _)
  have tm (i) (hi : i ∈ T) : i ∈ K ∪ S := by
    rcases (ts i hi).1 with h|h
    · exact mem_union_right _ h
    · exact mem_union_left _ h.2
  have um (i) (hi : i ∈ U) : i ∈ K ∪ S' := by
    rcases (us i hi).1 with h|h
    · exact mem_union_right _ h
    · exact mem_union_left _ h.2
  have ready : Ready M G L a b c f e T U := by
    refine ⟨fun h => o.blank.empty ((o.stage.off.adj _ _).mp ((bg.adj _ _).mp h)),
      km am,km o.kb,sm hc,sm' hf,km em,(bg.miss (keep em)).mpr o.me,
      (bg.keep _ _ _ (keep am)).mpr o.ma,(bg.keep _ _ _ (keep o.kb)).mpr o.mb,
      (qg.off.keep _ _ _ (free_of_other u v dc kh hc)).mpr ec,
      (rg.off.keep _ _ _ (free_of_other v u dc.symm kh hf)).mpr ef,?_,?_,ct,cu,?_⟩
    · intro i hi
      exact mem_inter.mpr ⟨sm (tm i hi),mem_missing.mpr
        ((qg.off.miss (free_of_other u v dc kh (tm i hi))).mpr (ts i hi).2)⟩
    · intro i hi
      exact mem_inter.mpr ⟨sm' (um i hi),mem_missing.mpr
        ((rg.off.miss (free_of_other v u dc.symm kh (um i hi))).mpr (us i hi).2)⟩
    · apply disjoint_left.mpr
      intro i ht hu'
      rcases (ts i ht).1 with h|⟨h,hk⟩ <;> rcases (us i hu').1 with g|⟨g,gk⟩
      · exact disjoint_left.mp dc h g
      · exact disjoint_left.mp u.avoidI h (kh gk)
      · exact disjoint_left.mp v.avoidI g (kh hk)
      · exact dd (h.symm.trans g)
  exact row_plus o.blank o.ha o.he o.my o.stage
    (u.weaken shield_ban) (qg.weaken shield_ban) ready

end
end V6.Row
