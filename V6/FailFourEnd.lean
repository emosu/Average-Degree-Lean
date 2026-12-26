import V6.ArmsPosition
import V6.FailPrefix
import V6.Patch
namespace V6.LastArms
open Color Row Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {V : Type} [Fintype V] {D : ℕ} {P Q : Color V D}
  {x y z v u t : V} {e a i c ξ : Fin D} {j l : ℕ}
  {K J W F : Finset (Fin D)} {w r : Fin 4 → V} {b d : Fin 4 → Fin D}

structure Diagram (Q : Color V D) (x y z : V) (K J : Finset (Fin D)) (e a : Fin D)
    (w r : Fin 4 → V) (b d : Fin 4 → Fin D) : Prop where
  sites : ∀ i j, i ≠ j → Arms.Sites x y z (w i) (w j) (r i) (r j)
  colors : ∀ i j, i ≠ j → Arms.Palette K a (b i) (b j) (d i) (d j)
  ea : Q.edge y z a
  eb : ∀ i, Q.edge z (w i) (b i)
  ec : ∀ i, Q.edge (w i) (r i) (d i)
  size : 6 ≤ J.card
  sub : J ⊆ K
  misses : ∀ i, ∀ c ∈ J, Q.miss (r i) c
  na : a ∉ J
  ne : e ∉ J
  nb : ∀ i, b i ∉ J
  nc : ∀ i, d i ∉ J

theorem four_end (blank : P.Blank x y) (fw : P.witness x y z a e false
    (P.missing x) (P.missing x) l W) (off : Off P Q x F)
    (my : Q.miss y e) (needed : K ⊆ F) (ke : e ∈ K) (ka : a ∈ K)
    (inside : ∀ i ∈ K, i ≠ a → i ≠ e → P.miss x i)
    (avoids : Disjoint F W) (budget : F.card ≤ 8+l)
    (g : Diagram Q x y z K J e a w r b d) : False := by
  have q := blank.transfer off.adj
  have same (i) : Q.miss x i ↔ P.miss x i :=
    not_congr (exists_congr fun v => off.star v i)
  have seen : P.sees x a := by
    by_contra ma
    have only (i) (hi : i ∈ K) (ne : i ≠ e) : Q.miss x i :=
      (same i).mpr (by by_cases h : i = a; exact h.symm ▸ ma; exact inside i hi h ne)
    obtain ⟨T,adj,_⟩ := Arms.lemma_8_2 (show Arms.Four K Q x y z e a w r b d J from
      ⟨g.sites,g.colors,q.empty,ke,only,my,g.ea,g.eb,g.ec,g.size,g.sub,g.misses,g.na,g.ne,g.nb,g.nc⟩)
    exact q.block T adj
  obtain ⟨v,hv⟩ := seen
  have qv := (off.star v a).mpr hv
  have only (i) (hi : i ∈ K) (ne : i ≠ e) : (Q.cut x v).miss x i := by
    by_cases h : i = a
    · exact h.symm ▸ cut_miss qv
    exact cut_spare ((same i).mpr (inside i hi h ne))
  have keep {s u : V} {i : Fin D} (sx : x ≠ s) (ux : x ≠ u) (ed : Q.edge s u i) :
      (Q.cut x v).edge s u i :=
    ⟨ed,fun h => h.elim (fun p => sx p.1.symm) (fun p => ux p.1.symm)⟩
  have site (i : Fin 4) : x ≠ w i ∧ x ≠ r i := by
    obtain ⟨j,ne⟩ := exists_ne i
    exact ⟨(g.sites i j ne.symm).xw,(g.sites i j ne.symm).xt⟩
  have xz := (g.sites 0 1 (by decide)).xz
  obtain ⟨T,adj,tk⟩ := Arms.lemma_8_2 (show Arms.Four K (Q.cut x v) x y z e a w r b d J from
    ⟨g.sites,g.colors,fun h => q.empty (cut_adj.mp h).1,ke,only,cut_spare my,
      keep blank.ne xz g.ea,fun i => keep xz (site i).1 (g.eb i),
      fun i => keep (site i).1 (site i).2 (g.ec i),g.size,g.sub,
      fun i c h => cut_spare (g.misses i c h),g.na,g.ne,g.nb,g.nc⟩)
  have mv : P.levelMove x y a e false (P.missing x) (P.missing x) l W := by
    refine ⟨v,hv,F,needed ka,needed ke,by simpa using avoids,
      (card_le_card sdiff_subset).trans (budget.trans (by omega)),
      fun _ => (card_le_card inter_subset_left).trans budget,T,?_,?_,?_⟩
    · intro s t
      rw [aug,adj,aug,cut_adj,off.adj,aug]
      by_cases h : s = x ∧ t = v ∨ t = x ∧ s = v
      · have hh : P.adj s t := by
          rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact ⟨_,hv⟩
          · exact ⟨_,P.symm hv⟩
        exact iff_of_true (.inr h) (.inl hh)
      simp [h]
    · have vy : v ≠ y := by rintro rfl; exact blank.empty ⟨_,hv⟩
      rw [adj,aug,cut_adj]
      rintro (⟨_,n⟩|⟨_,h⟩|⟨_,h⟩)
      · exact n (.inl ⟨rfl,rfl⟩)
      · exact vy h
      · exact blank.ne h
    · intro s t i hi
      have hn := mem_compl.mp hi
      rw [tk s t i (fun h => hn (needed h))]
      have eq := off.keep s t i hn
      refine ⟨fun f => ⟨eq.mpr f,?_⟩,fun f => eq.mp f.1⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hn ((P.uniq f hv).symm ▸ needed ka)
      · exact hn ((P.uniq (P.symm f) hv).symm ▸ needed ka)
  rcases fw with ⟨no,rfl⟩|⟨_,c,rfl,_,no⟩ <;> exact no mv

end
end V6.LastArms