import V6.TwoEnds
import V6.TwoMoves

namespace V6.Row
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {K F : Finset (Fin D)} {L : Sites V}
  {P Q R : Color V D} {x y z w t v : V} {a b c d e i j : Fin D}

/-- Lemma 3.2(i). P denotes the coloring immediately after the successful
preparation, i = λ and j = μ. Opening at the second sweep suffices. -/
theorem second_open (hw : P.edge w t i) (survived : (P.sweep x j b).miss t b)
    (ij : i ≠ j) (bi : b ≠ i)
    (notyet : (P.sweep x j b).edge z w b)
    (hit : ¬ ((P.sweep x j b).sweep x i b).edge z w b) :
    let R := (P.sweep x j b).sweep x i b
    R.edge w t b ∧ R.edge z w i ∧ R.miss t i ∧ ¬ R.link i b x t := by
  let S := P.sweep x j b
  have jx : ¬ S.link i b x z := by
    intro hl
    apply hit
    change (S.sweep x i b).edge z w b
    rw [sweep_edge,if_neg (not_not.mpr hl)]
    exact notyet
  have hi : S.edge w t i := (sweep_fixed ij bi.symm).mpr hw
  have nz : ¬ S.link i b x w := fun hl => jx ((sameSide (.inr notyet)).mpr hl)
  have nt : ¬ S.link i b x t := fun hl => nz ((sameSide (.inl hi)).mpr hl)
  have mb : S.miss t b := survived
  change (S.sweep x i b).edge w t b ∧ (S.sweep x i b).edge z w i ∧
    (S.sweep x i b).miss t i ∧ ¬ (S.sweep x i b).link i b x t
  simp only [sweep_edge, sweep_miss, sweep_link, if_pos nz, if_pos jx, if_pos nt,
    Equiv.swap_apply_right,Equiv.swap_apply_left]
  exact ⟨hi,notyet,mb,nt⟩

/-- A palette restriction on actual recolorings, with x untouched. -/
structure Off (P Q : Color V D) (x : V) (K : Finset (Fin D)) : Prop where
  adj : ∀ u v, Q.adj u v ↔ P.adj u v
  keep : Keeps K P Q
  star : ∀ v c, Q.edge x v c ↔ P.edge x v c

theorem Off.join {J : Finset (Fin D)} (h : Off P Q x K) (g : Off Q R x J) :
    Off P R x (K ∪ J) :=
  ⟨fun _ _ => (g.adj _ _).trans (h.adj _ _), fun u v i hi =>
    (g.keep u v i (fun a => hi (mem_union_right _ a))).trans
      (h.keep u v i (fun a => hi (mem_union_left _ a))),
    fun _ _ => (g.star _ _).trans (h.star _ _)⟩

theorem Off.sweep (P : Color V D) (x : V) (hi : i ∈ K) (hj : j ∈ K) :
    Off P (P.sweep x i j) x K := by
  refine ⟨fun _ _ => sweep_adj,?_,?_⟩
  · intro u v c hn
    exact sweep_fixed (by rintro rfl; exact hn hi) (by rintro rfl; exact hn hj)
  · intro v c
    rw [sweep_edge, if_neg (not_not.mpr (show P.link i j x x from .refl))]

structure Ready (K : Finset (Fin D)) (P : Color V D) (L : Sites V)
    (a b c d e : Fin D) (T U : Finset (Fin D)) : Prop where
  blank : ¬ P.adj L.x L.y
  ka : a ∈ K
  kb : b ∈ K
  kc : c ∈ K
  kd : d ∈ K
  ke : e ∈ K
  my : P.miss L.y e
  ea : P.edge L.y L.z a
  eb : P.edge L.z L.w b
  ec : P.edge L.w L.t c
  ed : P.edge L.w L.u d
  ts : T ⊆ K ∩ P.missing L.t
  us : U ⊆ K ∩ P.missing L.u
  ct : T.card = 2
  cu : U.card = 2
  dis : Disjoint T U

variable {T U : Finset (Fin D)}

theorem Ready.erase [Fintype V] (r : Ready K P L a b c d e T U) (v : V) :
    Ready K (P.cut L.x v) L a b c d e T U := by
  have keep {s w : V} {j : Fin D} (hs : L.x ≠ s) (hw : L.x ≠ w)
      (he : P.edge s w j) : (P.cut L.x v).edge s w j :=
    ⟨he,fun h => h.elim (fun a => hs a.1.symm) (fun a => hw a.1.symm)⟩
  have sub {t : V} : K ∩ P.missing t ⊆ K ∩ (P.cut L.x v).missing t := by
    intro j hj
    obtain ⟨hk,hm⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨hk, mem_missing.mpr (cut_spare (mem_missing.mp hm))⟩
  exact ⟨fun h => r.blank (cut_adj.mp h).1, r.ka,r.kb,r.kc,r.kd,r.ke,cut_spare r.my,
    keep L.xy L.xz r.ea,keep L.xz L.xw r.eb,keep L.xw L.xt r.ec,keep L.xw L.xu r.ed,
    r.ts.trans sub,r.us.trans sub,r.ct,r.cu,r.dis⟩

theorem Ready.complete [Fintype V] (r : Ready K P L a b c d e T U)
    (h : ∀ i ∈ K, i ≠ e → P.miss L.x i) : Completes K P L.x L.y :=
  lemma_3_1 r.blank r.ke r.ka r.kb r.kc r.kd h r.my r.ea r.eb r.ec r.ed
    r.ts r.us r.ct r.cu r.dis

end
end V6.Row
