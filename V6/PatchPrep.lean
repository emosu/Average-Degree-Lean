import V6.Patch
import V6.PrepCore

/-! Choose the two changes at one terminal independently in the original
coloring, then apply both after the opening without losing either absence. -/
namespace V6.Row
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P Q R B : Color V D}
    {x w t : V} {L : Sites V} {a b e d i : Fin D}
    {F I O H K A A₁ A₂ J₁ J₂ : Finset (Fin D)}
    {m n r s : ℕ}

theorem Stage.sep (u : Stage P Q x A H A₁ J₁ m n) :
    Disjoint (A₁ ∪ J₁) H := disjoint_union_left.mpr ⟨u.avoidI,u.avoidO⟩

theorem Stage.patch (u : Stage P Q x A H A₁ J₁ m n)
    (v : Stage P R x A H A₂ J₂ r s) (da : Disjoint A₁ A₂) (dj : Disjoint J₁ J₂) :
    ∃ T : Color V D, Stage Q T x A H A₂ J₂ r s ∧ Stage R T x A H A₁ J₁ m n := by
  have du : Disjoint (A₁ ∪ J₁) (A₂ ∪ J₂) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨da,v.outside.symm.mono_left u.inside⟩,
     disjoint_union_right.mpr ⟨u.outside.mono_right v.inside,dj⟩⟩
  obtain ⟨T,hu,hv⟩ := u.off.patch v.off du
  exact ⟨T,⟨hu,v.inside,v.outside,v.avoidI,v.avoidO,v.ic,v.oc⟩,
    ⟨hv,u.inside,u.outside,u.avoidI,u.avoidO,u.ic,u.oc⟩⟩

theorem shield_sub : insert e (insert a I) ⊆ shield F I O a e := by
  intro i hi
  simp only [shield,mem_insert,mem_union] at *
  tauto

theorem shield_pal : I ∪ O ⊆ shield F I O a e :=
  fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h))

theorem shield_ban : F ⊆ shield F I O a e :=
  fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h))

def Prepared (Q : Color V D) (w t : V) (d : Fin D) (K S : Finset (Fin D)) :=
  (∃ c ∈ K ∪ S, Q.edge w t c) ∧
   ∃ U : Finset (Fin D), U.card = 2 ∧
    ∀ i ∈ U, (i ∈ S ∨ i = d ∧ i ∈ K) ∧ Q.miss t i

theorem prep_both [Fintype V] (o : Opened P B L F I O a e b)
    (ot : ∀ c, P.edge L.w t c → B.edge L.w t c)
    (hu : Full P L.x L.w t (shield F I O a e) (insert e (insert a I)) A₁ J₁)
    (hv : Single P B L.x t d (shield F I O a e) (insert e (insert a I)) A₂ J₂)
    (da : Disjoint A₁ A₂) (dj : Disjoint J₁ J₂) :
    ∃ T, Stage B T L.x (P.missing L.x) (shield F I O a e) (A₁ ∪ A₂) (J₁ ∪ J₂) 3 3 ∧
      Prepared T L.w t d (insert e (insert a I)) (A₁ ∪ A₂) := by
  let K := insert e (insert a I)
  let H := shield F I O a e
  have kh : K ⊆ H := shield_sub
  have ih : I ∪ O ⊆ H := shield_pal
  obtain ⟨Q,u,⟨c,hc,ec⟩,m,hm,em⟩ := hu
  obtain ⟨R,v,hn⟩ := hv
  obtain ⟨C,uc,vc⟩ := u.patch v da dj
  have pc : Stage P C L.x (P.missing L.x) H (A₁ ∪ A₂) (J₁ ∪ J₂) 3 3 := u.join uc
  obtain ⟨T,bt,ct⟩ := o.stage.off.patch pc.off (pc.sep.symm.mono_left ih)
  have st : Stage B T L.x (P.missing L.x) H (A₁ ∪ A₂) (J₁ ∪ J₂) 3 3 :=
    ⟨bt,pc.inside,pc.outside,pc.avoidI,pc.avoidO,pc.ic,pc.oc⟩
  have notOp {j} (hj : j ∈ A₁ ∪ A₂) : j ∉ I ∪ O :=
    disjoint_left.mp pc.avoidI hj ∘ @ih j
  have nj₁ {j} (hj : j ∈ A₁) : j ∉ A₂ ∪ J₂ :=
    fun h => (mem_union.mp h).elim (disjoint_left.mp da hj)
      (disjoint_left.mp v.outside.symm (u.inside hj))
  have nj₂ {j} (hj : j ∈ A₂) : j ∉ A₁ ∪ J₁ :=
    fun h => (mem_union.mp h).elim (disjoint_left.mp da.symm hj)
      (disjoint_left.mp u.outside.symm (v.inside hj))
  have hm' : m ∈ A₁ ∪ A₂ := mem_union_left _ hm
  have mt : T.miss t m := (ct.miss (notOp hm')).mpr ((uc.off.miss (nj₁ hm)).mpr em)
  refine ⟨T,st,⟨c,?_,?_⟩,?_⟩
  · exact union_subset_union (Subset.refl _) subset_union_left hc
  · rcases mem_union.mp hc with hk|ha
    · have old := (u.off.keep _ _ _ (disjoint_left.mp u.sep.symm (kh hk))).mp ec
      exact (bt.keep _ _ _ (disjoint_left.mp pc.sep.symm (kh hk))).mpr (ot c old)
    · exact (ct.keep _ _ c (notOp (mem_union_left _ ha))).mpr
        ((uc.off.keep _ _ _ (nj₁ ha)).mpr ec)
  · have exists_n : ∃ j, j ≠ m ∧ (j ∈ A₁ ∪ A₂ ∨ j = d ∧ j ∈ K) ∧ T.miss t j := by
      rcases hn with ⟨j,hj,ej⟩|⟨hd,ed⟩
      · have hj' : j ∈ A₁ ∪ A₂ := mem_union_right _ hj
        refine ⟨j,?_,.inl hj',(ct.miss (notOp hj')).mpr ((vc.off.miss (nj₂ hj)).mpr ej)⟩
        rintro rfl
        exact disjoint_left.mp da hm hj
      · refine ⟨d,?_,.inr ⟨rfl,hd⟩,(bt.miss (disjoint_left.mp pc.sep.symm (kh hd))).mpr ed⟩
        rintro rfl
        exact disjoint_left.mp u.avoidI hm (kh hd)
    obtain ⟨j,ne,hj,ej⟩ := exists_n
    refine ⟨{j,m},by simp [ne],?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|g
    · exact ⟨hj,ej⟩
    · rw [mem_singleton.mp g]
      exact ⟨.inl hm',mt⟩

end
end V6.Row
