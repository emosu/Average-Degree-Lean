import V6.LCount

/-! The image map for a triple in I. Both edges starting at t change
color. An internal visit to a distinguished vertex is permitted. -/
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t : V} {e a b c i j : Fin D}
  {Q : Space P x y} {r : Tag V D} {o : Obs P x y}

theorem i_data (q : o ∈ Iset P x y e t) :
    Line o.1 t o.2 ∧ o.2.b ∉ pal P x e ∧ o.2.c ∈ pal P x e ∧
      o.2.c ≠ o.2.a ∧ o.1.val.miss t o.2.b := by
  obtain ⟨g,mb⟩ := mem_filter.mp q
  obtain ⟨n,ca⟩ := mem_filter.mp g
  obtain ⟨l,b,c⟩ := mem_rows.mp n
  exact ⟨l,b,c,ca,mb⟩

omit [Fintype V] in
private theorem no_loss {R : Color V D} {s : V}
    (safe : R.link b c t s → ¬ R.miss s b ∧ ¬ R.miss s c) (i : Fin D) :
    (R.change b c t).miss s i ↔ R.miss s i := by
  rw [change_miss]
  split
  · rename_i linked
    obtain ⟨u,v⟩ := safe linked
    by_cases ib : i = b
    · rw [ib,Equiv.swap_apply_left]
      exact iff_of_false v u
    by_cases ic : i = c
    · rw [ic,Equiv.swap_apply_right]
      exact iff_of_false u v
    rw [Equiv.swap_apply_of_ne_of_ne ib ic]
  · rfl

private theorem good_turn (h : AtT G P x y e t)
    (q : (Q,r) ∈ Iset P x y e t) (no : (Q,r) ∉ Eset P x y e t) :
    ∃ R : Space P x y, R.val = Q.val.change r.b r.c t := by
  obtain ⟨l,nb,pc,ca,mb⟩ := i_data q
  have b := (h.sample Q).B
  have nc : r.b ≠ r.c := fun bc => nb (bc.symm ▸ pc)
  have mx : ¬ Q.val.miss x r.b := fun m => nb
    (mem_insert_of_mem (mem_missing.mpr ((Q.property.2.1 _).mp m)))
  have me := (Q.property.2.2 e).mpr h.my
  have no' : ¬ (if r.c = e then Q.val.link r.b r.c t y else Q.val.link r.b r.c t x) :=
    fun hh => no (mem_filter.mpr ⟨q,hh⟩)
  have sx : Q.val.link r.b r.c t x → ¬ Q.val.miss x r.b ∧ ¬ Q.val.miss x r.c := by
    intro lx
    refine ⟨mx,fun mc => ?_⟩
    by_cases ce : r.c = e
    · exact b.block.disj b.ne b.empty mc (ce.symm ▸ me)
    rw [if_neg ce] at no'
    exact no' lx
  have sy : Q.val.link r.b r.c t y → ¬ Q.val.miss y r.b ∧ ¬ Q.val.miss y r.c := by
    intro ly
    by_cases ce : r.c = e
    · rw [if_pos ce] at no'
      exact (no' ly).elim
    have mc : Q.val.miss x r.c :=
      (Q.property.2.1 _).mpr (mem_missing.mp ((mem_insert.mp pc).resolve_left ce))
    refine ⟨fun my => ?_,fun my => b.block.disj b.ne b.empty mc my⟩
    have path := link_symm (link_flip.mp (b.block.linked b.ne b.empty mc my))
    have alt := third nc b.ne.symm (.inl my) (.inr mc) (.inl mb) path (link_symm ly)
    exact alt.elim h.ty h.xt.symm
  exact ⟨⟨Q.val.change r.b r.c t,fun _ _ => change_adj.trans (Q.property.1 _ _),
    fun i => (no_loss sx i).trans (Q.property.2.1 i),
    fun i => (no_loss sy i).trans (Q.property.2.2 i)⟩,rfl⟩

private def revTag (r : Tag V D) : Tag V D := ⟨r.z,r.w,r.a,r.c,r.b⟩

private theorem turn_image (h : AtT G P x y e t) (q : (Q,r) ∈ Iset P x y e t)
    (no : (Q,r) ∉ Eset P x y e t) :
    ∃ R : Space P x y, R.val = Q.val.change r.b r.c t ∧
      (R,revTag r) ∈ Imset P x y e t := by
  obtain ⟨l,nb,pc,ca,mb⟩ := i_data q
  obtain ⟨R,eq⟩ := good_turn h q no
  have ab : r.a ≠ r.b := fun he => nb (mem_insert_of_mem (he ▸ l.inside))
  have ac : r.a ≠ r.c := Ne.symm ca
  have ww : Q.val.link r.b r.c t r.w :=
    (sameSide (i := r.b) (.inr (Q.val.symm l.wt))).mp .refl
  have zz : Q.val.link r.b r.c t r.z :=
    (sameSide (.inl l.zw)).mpr ww
  have now : Line R t (revTag r) := by
    refine ⟨l.inside,?_,?_,?_⟩
    · change R.val.edge y r.z r.a
      rw [eq,change_edge,Equiv.swap_apply_of_ne_of_ne ab ac,ite_self]
      exact l.yz
    · change R.val.edge r.z r.w r.c
      rw [eq,change_edge,if_pos zz,Equiv.swap_apply_right]
      exact l.zw
    · change R.val.edge r.w t r.b
      rw [eq,change_edge,if_pos ww,Equiv.swap_apply_left]
      exact l.wt
  refine ⟨R,eq,mem_filter.mpr ⟨mem_rows.mpr ⟨now,pc,nb⟩,?_,?_⟩⟩
  · change R.val.miss t r.c
    rw [eq,change_miss,if_pos (show Q.val.link r.b r.c t t from .refl),Equiv.swap_apply_right]
    exact mb
  · change r.c = e ∨ ¬ R.val.link r.c r.b x t
    by_cases ce : r.c = e
    · exact .inl ce
    refine .inr (fun path => no (mem_filter.mpr ⟨q,?_⟩))
    change if r.c = e then Q.val.link r.b r.c t y else Q.val.link r.b r.c t x
    rw [if_neg ce]
    rw [eq] at path
    exact link_symm (change_link.mp (link_flip.mp path))

private theorem raw_image (h : AtT G P x y e t)
    (q : o ∈ Iset P x y e t \ Eset P x y e t) :
    ∃ R : Space P x y, R.val = o.1.val.change o.2.b o.2.c t ∧
      (R,revTag o.2) ∈ Imset P x y e t :=
  turn_image h (mem_sdiff.mp q).1 (mem_sdiff.mp q).2

theorem lowI (h : AtT G P x y e t) :
    (Iset P x y e t).card ≤ (Eset P x y e t).card + (Imset P x y e t).card := by
  have le : (Iset P x y e t \ Eset P x y e t).card ≤ (Imset P x y e t).card := by
    let act (u : Obs P x y) : Obs P x y :=
      if hu : u ∈ Iset P x y e t \ Eset P x y e t then
        ((raw_image h hu).choose,revTag u.2) else u
    apply card_le_card_of_injOn act
    · intro u hu
      rw [show act u = ((raw_image h hu).choose,revTag u.2) by unfold act; rw [dif_pos hu]]
      exact (raw_image h hu).choose_spec.2
    · intro u hu v hv he
      change u ∈ Iset P x y e t \ Eset P x y e t at hu
      change v ∈ Iset P x y e t \ Eset P x y e t at hv
      unfold act at he
      rw [dif_pos hu,dif_pos hv] at he
      obtain ⟨eq,ht⟩ := Prod.mk.inj he
      have tags := congrArg revTag ht
      change u.2 = v.2 at tags
      refine Prod.ext (Subtype.ext ?_) tags
      have f := congrArg Subtype.val eq
      rw [(raw_image h hu).choose_spec.1,(raw_image h hv).choose_spec.1,tags] at f
      have back := congrArg (fun R : Color V D => R.change v.2.b v.2.c t) f
      dsimp only at back
      rwa [change_twice,change_twice] at back
  have sub : Eset P x y e t ⊆ Iset P x y e t := filter_subset _ _
  rw [← card_sdiff_add_card_eq_card sub,add_comm]
  exact Nat.add_le_add_left le _

end
end V6.LCount
