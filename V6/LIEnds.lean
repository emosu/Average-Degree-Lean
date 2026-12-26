import V6.LI
import V6.LBasic

/-! Color-pair accounting in Lemma 3.5. Both ordinary endpoints and
exceptional triples occupy the same space of keys. Their terminal is
uniquely determined by the other endpoint, x or y. -/
namespace V6.LCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t s : V} {e a b c i j : Fin D}
  {Q : Space P x y} {r : Tag V D} {o : Obs P x y}

private abbrev Key (P : Color V D) (x y : V) := Space P x y × Fin D × Fin D
private def entry (o : Obs P x y) : Key P x y := (o.1,o.2.b,o.2.c)

private theorem key_inj : Set.InjOn entry (Eset P x y e t : Set (Obs P x y)) := by
  rintro ⟨Q,r⟩ hv ⟨R,u⟩ hw eq
  have l : Line Q t r := (i_data (mem_filter.mp hv).1).1
  have m : Line R t u := (i_data (mem_filter.mp hw).1).1
  change (Q,r.b,r.c) = (R,u.b,u.c) at eq
  obtain ⟨rfl,bc⟩ := Prod.mk.inj eq
  obtain ⟨be,ce⟩ := Prod.mk.inj bc
  have wt := l.wt
  rw [ce] at wt
  have we := Q.val.det (Q.val.symm wt) (Q.val.symm m.wt)
  have zw := l.zw
  rw [we,be] at zw
  have ze := Q.val.det (Q.val.symm zw) (Q.val.symm m.zw)
  rw [l.ext m ze we]

private def bucket (P : Color V D) (x y : V) (e : Fin D) (t : V) : Finset (Key P x y) :=
  Cset P x y e t ∪ (Eset P x y e t).image entry

private theorem bucket_card (P : Color V D) (x y : V) (e : Fin D) (t : V) :
    (bucket P x y e t).card = (Cset P x y e t).card + (Eset P x y e t).card := by
  have h : Disjoint (Cset P x y e t) ((Eset P x y e t).image entry) := by
    apply disjoint_left.mpr
    intro k hc he
    obtain ⟨o,ho,rfl⟩ := mem_image.mp he
    have m : o.1.val.miss t o.2.c := (mem_filter.mp (mem_filter.mp hc).2.2).2.1
    have l := (i_data (mem_filter.mp ho).1).1
    exact m ⟨_,o.1.val.symm l.wt⟩
  rw [bucket,card_union_of_disjoint h,card_image_of_injOn key_inj]

private theorem bucket_info (h : AtT G P x y e t)
    (q : (Q,b,c) ∈ bucket P x y e t) :
    b ∉ pal P x e ∧ c ∈ pal P x e ∧
      (Q.val.miss t b ∨ Q.val.miss t c) ∧
      Q.val.link b c (if c = e then y else x) t := by
  rcases mem_union.mp q with hc|he
  · obtain ⟨out,inp⟩ := (mem_filter.mp hc).2
    obtain ⟨inA,mt,path⟩ := mem_filter.mp inp
    change c ∈ P.missing x at inA
    have ce : c ≠ e := fun eq =>
      h.frame.B.block.disj h.frame.B.ne h.frame.B.empty (mem_missing.mp inA) (eq.symm ▸ h.my)
    rw [if_neg ce]
    exact ⟨out,mem_insert_of_mem inA,.inr mt,link_flip.mp path⟩
  · obtain ⟨⟨R,u⟩,hu,eq⟩ := mem_image.mp he
    change (R,u.b,u.c) = (Q,b,c) at eq
    obtain ⟨rfl,bc⟩ := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj bc
    obtain ⟨qi,except⟩ := mem_filter.mp hu
    obtain ⟨_,out,inp,_,mt⟩ := i_data qi
    refine ⟨out,inp,.inl mt,link_symm ?_⟩
    change if u.c = e then R.val.link u.b u.c t y else R.val.link u.b u.c t x at except
    split <;> rename_i d <;> simpa only [d,if_true,if_false] using except

private theorem bucket_unique (h : AtT G P x y e t) (g : AtT G P x y e s)
    (u : (Q,b,c) ∈ bucket P x y e t) (v : (Q,b,c) ∈ bucket P x y e s) : s = t := by
  obtain ⟨nb,pc,mt,l⟩ := bucket_info h u
  obtain ⟨_,_,ms,k⟩ := bucket_info g v
  have ne : b ≠ c := fun eq => nb (eq.symm ▸ pc)
  have mc : Q.val.miss (if c = e then y else x) c := by
    split
    · rename_i d
      exact (Q.property.2.2 _).mpr (d.symm ▸ h.my)
    · rename_i d
      exact (Q.property.2.1 _).mpr (mem_missing.mp ((mem_insert.mp pc).resolve_left d))
  have nt : (if c = e then y else x) ≠ t := by split; exact h.ty.symm; exact h.xt
  have ns : s ≠ (if c = e then y else x) := by split; exact g.ty; exact g.xt.symm
  exact (third ne nt (.inr mc) mt ms l k).resolve_left ns

theorem CE_total (h : Setup G P x y e) (T : Finset V) (nx : x ∉ T)
    (small : ∀ t ∈ T, 3 * G.deg t < D) :
    ∑ t ∈ T, ((Cset P x y e t).card + (Eset P x y e t).card) ≤
      Fintype.card (Space P x y) * (G.deg x - 2) * (D - G.deg x + 1 + 1) := by
  have setup (t) (ht : t ∈ T) : AtT G P x y e t := ⟨h,fun eq => nx (eq.symm ▸ ht),small t ht⟩
  have dis : Set.PairwiseDisjoint (↑T : Set V) (bucket P x y e) := by
    intro t ht s hs ne
    apply disjoint_left.mpr
    rintro ⟨Q,b,c⟩ u v
    exact ne (bucket_unique (setup t ht) (setup s hs) u v).symm
  have cover : T.biUnion (bucket P x y e) ⊆
      (univ : Finset (Space P x y)) ×ˢ ((pal P x e)ᶜ ×ˢ pal P x e) := by
    rintro ⟨Q,b,c⟩ q
    obtain ⟨t,ht,hq⟩ := mem_biUnion.mp q
    obtain ⟨ob,ic,_⟩ := bucket_info (setup t ht) hq
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_compl.mpr ob,ic⟩⟩
  have k := card_le_card cover
  have me : e ∉ P.missing x := fun he =>
    h.frame.B.block.disj h.frame.B.ne h.frame.B.empty (mem_missing.mp he) h.my
  have psize : (pal P x e).card = D - G.deg x + 1 + 1 := by
    rw [pal,card_insert_of_not_mem me,h.in_card]
  rw [card_biUnion dis,card_product,card_product,card_univ,h.out_card,psize,← Nat.mul_assoc] at k
  simpa only [bucket_card] using k

end
end V6.LCount
