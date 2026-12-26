import V6.MaskBase

/-! Erasing and restoring the four designated edges for Lemma 7.1. -/
namespace V6.Color.Mask
open scoped Classical
variable {V : Type} {D : ℕ} {P Q : Color V D} {x y v u t w r s : V}
  {a i j e b c d f : Fin D}

private theorem cut_other (m : P.miss w c) : (P.cut x y).miss w c := by
  rintro ⟨z, h, _⟩
  exact m ⟨z, h⟩

private theorem cut_far (h : P.edge x y a) : (P.cut x y).miss y a := by
  rintro ⟨z, he, n⟩
  exact n (.inr ⟨P.det he (P.symm h), rfl⟩)

/-- Restore a single edge after an arbitrary recoloring of all other edges. -/
private theorem restore (h : P.edge x y a)
    (hg : ∀ r s, Q.adj r s ↔ (P.cut x y).adj r s)
    (mx : Q.miss x b) (my : Q.miss y b) :
    ∃ R : Color V D, (∀ r s, R.adj r s ↔ P.adj r s) ∧
      ∀ {w c}, Q.miss w c → (c ≠ b ∨ (w ≠ x ∧ w ≠ y)) → R.miss w c := by
  have hn : ¬ Q.adj x y := fun e =>
    (cut_adj.mp ((hg x y).mp e)).2 (.inl ⟨rfl, rfl⟩)
  have ne := adj_ne (P := P) (u := x) (v := y) ⟨_, h⟩
  refine ⟨fill ne hn mx my, ?_, ?_⟩
  · intro r s
    rw [fill_adj, aug, hg, cut_adj]
    constructor
    · rintro (⟨hr, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hr
      · exact ⟨_, h⟩
      · exact ⟨_, P.symm h⟩
    · intro e
      by_cases hs : r = x ∧ s = y ∨ s = x ∧ r = y
      · exact .inr hs
      · exact .inl ⟨e, hs⟩
  · rintro w c m hc ⟨z, e | ⟨d, eq⟩⟩
    · exact m ⟨_, e⟩
    · have hw := hc.resolve_left (fun h' => h' eq)
      exact d.elim (fun g => hw.1 g.1) (fun g => hw.2 g.2)

private theorem no_completion (B : P.Blank x y) (p : Points x y v u t)
    (hxv : P.edge x v a) (hyu : P.edge y u a) (hvt : P.edge v t i) :
    Deny (((P.cut x v).cut y u).cut v t) x y v u t := by
  have yu : (P.cut x v).edge y u a := by
    refine ⟨hyu, ?_⟩
    rintro (h | h)
    · exact p.xy h.1.symm
    · exact p.xu h.1.symm
  have vt : ((P.cut x v).cut y u).edge v t i := by
    refine ⟨⟨hvt, ?_⟩, ?_⟩
    · rintro (h | h)
      · exact p.xv h.1.symm
      · exact p.xt h.1.symm
    · rintro (h | h)
      · exact p.yv h.1.symm
      · exact p.yt h.1.symm
  intro Q hQ b c d f bc cd bf xb vb xc yc yd ud vf tf
  obtain ⟨R, hR, hr⟩ := restore vt hQ vf tf
  obtain ⟨S, hS, hs⟩ := restore yu hR
    (hr yd (.inr ⟨p.yv,p.yt⟩)) (hr ud (.inr ⟨p.vu.symm,p.ut⟩))
  obtain ⟨T, hT, ht⟩ := restore hxv hS
    (hs (hr xb (.inl bf)) (.inr ⟨p.xy,p.xu⟩))
    (hs (hr vb (.inl bf)) (.inr ⟨p.yv.symm,p.vu⟩))
  have B' : T.Blank x y := B.transfer hT
  exact B'.block.disj B'.ne B'.empty
    (ht (hs (hr xc (.inr ⟨p.xv,p.xt⟩)) (.inl cd)) (.inl bc.symm))
    (ht (hs (hr yc (.inr ⟨p.yv,p.yt⟩)) (.inl cd)) (.inl bc.symm))

/-- After erasure the required absences are guaranteed, without requiring
that any of the other colors be present. -/
theorem setup (B : P.Blank x y) (hxv : P.edge x v a) (hyu : P.edge y u a)
    (hxi : P.miss x i) (hxj : P.miss x j) (hye : P.miss y e) (hui : P.miss u i)
    (hij : i ≠ j) (hvt : P.edge v t i) (htj : P.miss t j) :
    ∃ Q : Color V D, Points x y v u t ∧ Palette a i j e ∧ Deny Q x y v u t ∧
      Q.miss x a ∧ Q.miss x i ∧ Q.miss x j ∧ Q.miss y a ∧ Q.miss y e ∧
      Q.miss v a ∧ Q.miss v i ∧ Q.miss u a ∧ Q.miss u i ∧ Q.miss t i ∧ Q.miss t j := by
  have p : Points x y v u t := by
    refine ⟨B.ne, adj_ne ⟨a,hxv⟩, ?_, ?_, ?_, adj_ne ⟨a,hyu⟩, ?_, ?_,
      adj_ne ⟨i,hvt⟩, ?_⟩
    · rintro rfl
      exact B.empty ⟨_, P.symm hyu⟩
    · rintro rfl
      exact hxi ⟨_, P.symm hvt⟩
    · rintro rfl
      exact B.empty ⟨_, hxv⟩
    · rintro rfl
      exact B.block.disj B.ne B.empty hxj htj
    · rintro rfl
      exact B.ne (P.det (P.symm hxv) (P.symm hyu))
    · rintro rfl
      exact hui ⟨_, P.symm hvt⟩
  have k : Palette a i j e := by
    refine ⟨?_, ?_, ?_, hij, ?_, ?_⟩
    · rintro rfl
      exact hxi ⟨_, hxv⟩
    · rintro rfl
      exact hxj ⟨_, hxv⟩
    · rintro rfl
      exact hye ⟨_, hyu⟩
    · rintro rfl
      exact B.block.disj B.ne B.empty hxi hye
    · rintro rfl
      exact B.block.disj B.ne B.empty hxj hye
  have yu : (P.cut x v).edge y u a :=
    ⟨hyu, fun h => h.elim (fun g => p.xy g.1.symm) (fun g => p.xu g.1.symm)⟩
  have vt : ((P.cut x v).cut y u).edge v t i :=
    ⟨⟨hvt, fun h => h.elim (fun g => p.xv g.1.symm) (fun g => p.xt g.1.symm)⟩,
      fun h => h.elim (fun g => p.yv g.1.symm) (fun g => p.yt g.1.symm)⟩
  exact ⟨_, p, k, no_completion B p hxv hyu hvt,
    cut_other (cut_other (cut_miss hxv)),
    cut_other (cut_other (cut_other hxi)),
    cut_other (cut_other (cut_other hxj)),
    cut_other (cut_miss yu),
    cut_other (cut_other (cut_other hye)),
    cut_other (cut_other (cut_far hxv)),
    cut_miss vt, cut_other (cut_far yu),
    cut_other (cut_other (cut_other hui)), cut_far vt,
    cut_other (cut_other (cut_other htj))⟩

end V6.Color.Mask
