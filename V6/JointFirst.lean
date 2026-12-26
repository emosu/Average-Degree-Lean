import V6.JointKept
import V6.JointNonBase

/-! The first count in Section 7 and the nonregular alternatives. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y v z t u w : V} {i c e a : Fin D} {A I R K : Finset (Fin D)} {j : ℕ} {fixed : Bool}

theorem irregular (b : P.Blank x y) (hi : I ⊆ P.missing x) (hv : v ∈ primed G P x y e fixed I j)
    (ev : P.edge x v a) (na : c ≠ a) (ne : c ≠ e)
    (co : c ∉ P.missing x) (no : ¬ regular P x y v fixed I j c) :
    fixed = true ∧ ∃ u i, Nonregular P x y u v (P.missing x \ I) a c i := by
  obtain ⟨hv,full⟩ := mem_filter.mp (mem_filter.mp hv).1
  obtain ⟨h,u,eu,s⟩ := nonregular_fixed b hv ev na ne no
  obtain ⟨mc,i,ii,r⟩ := s.resolve_left co
  have im := hi ii
  exact ⟨h,u,i,ev,eu,full h a u ev eu,mc,co,mem_sdiff.mpr
      ⟨im,fun t => (mem_sdiff.mp t).2 ii⟩,r⟩

theorem present (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hv : v ∈ primed G P x y e false (P.missing x) j) (mi : P.miss x i) : P.sees v i := by
  by_contra n
  obtain ⟨a,ea,_⟩ := candidate_iff.mp (mem_filter.mp (mem_filter.mp hv).1).1
  have ne : i ≠ a := fun eq => mi ⟨_,eq.symm ▸ ea⟩
  have ee : i ≠ e := fun eq => f.B.block.disj f.B.ne f.B.empty mi (eq.symm ▸ he)
  have reg : regular P x y v false (P.missing x) j i := by
    by_contra no
    exact Bool.false_ne_true (nonregular_fixed f.B
      (mem_filter.mp (mem_filter.mp hv).1).1 ea ne ee no).1
  obtain ⟨K,m,nk⟩ := reg
  obtain ⟨Q,b,ag,_⟩ := m.move.get f.B ((f.deg v).le.trans (h.cap v))
  exact b.block.disj b.ne b.empty ((ag.miss (mem_compl.mpr nk)).mp mi)
    ((ag.miss (mem_compl.mpr nk)).mp n)

def reserve (A I : Finset (Fin D)) (fixed : Bool) :=
  if fixed then A \ I else A

theorem regular_unique (h : G.Critical D) (f : Frame G P x y)
    (hr : 0 < (reserve (P.missing x) I fixed).card)
    (hl : fixed = false → 3*(8+j) ≤ (P.missing x).card)
    (v t : V) (vx : v ≠ x) (tx : t ≠ x)
    (r : regular P x y v fixed I j c) (s : regular P x y t fixed I j c)
    (mv : P.miss v c) (mt : P.miss t c) : v = t := by
  have ne (w : V) (wx : w ≠ x) (rw : regular P x y w fixed I j c) (mw : P.miss w c) :
      ¬ eligible P x w c (reserve (P.missing x) I fixed) := by
    obtain ⟨K,m,nk⟩ := rw
    apply (regular_outside f.B ((f.deg w).le.trans (h.cap w)) m.move wx mw nk
      (R := reserve (P.missing x) I fixed) ?_ ?_).2
    · unfold reserve; split; exact sdiff_subset; exact Subset.rfl
    · cases fixed
      · simpa [reserve,inter_comm] using (Nat.mul_le_mul_left 3 (m.ins rfl)).trans (hl rfl)
      · have d := disjoint_iff_inter_eq_empty.mp m.reserve.symm
        simp [reserve,d]
  exact determined hr (ne v vx r mv) (ne t tx s mt)

def regularAbs (P : Color V D) (x y v : V) (fixed : Bool) (I : Finset (Fin D))
    (j : ℕ) (C : Finset (Fin D)) :=
  ((P.missing v) \ (P.missing x ∪ C)).filter fun c => regular P x y v fixed I j c

theorem first_count (h : G.Critical D) (f : Frame G P x y)
    (hr : 0 < (reserve (P.missing x) I fixed).card)
    (hl : fixed = false → 3*(8+j) ≤ (P.missing x).card)
    (C : Finset (Fin D)) (nc : Disjoint C (P.missing x)) :
    (∑ v ∈ primed G P x y e fixed I j, (regularAbs P x y v fixed I j C).card) +
      C.card + 1 ≤ G.deg x := by
  let X := primed G P x y e fixed I j
  have nx {v} (hv : v ∈ X) : v ≠ x := by
    obtain ⟨_,ev,_⟩ := candidate_iff.mp (mem_filter.mp (mem_filter.mp hv).1).1
    exact Ne.symm (adj_ne ⟨_,ev⟩)
  have b : (∑ v ∈ X, (regularAbs P x y v fixed I j C).card) ≤
      ((P.missing x ∪ C)ᶜ).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun z => z.2)
    · intro z hz
      exact mem_compl.mpr (mem_sdiff.mp (mem_filter.mp (mem_sigma.mp hz).2).1).2
    · rintro ⟨v,c⟩ hv ⟨u,d⟩ hu eq
      change c = d at eq
      subst d
      obtain ⟨h₁,h₂⟩ := mem_sigma.mp hv
      obtain ⟨k₁,k₂⟩ := mem_sigma.mp hu
      obtain ⟨h₃,h₄⟩ := mem_filter.mp h₂
      obtain ⟨k₃,k₄⟩ := mem_filter.mp k₂
      have eq := regular_unique h f hr hl v u (nx h₁) (nx k₁) h₄ k₄
        (mem_missing.mp (mem_sdiff.mp h₃).1) (mem_missing.mp (mem_sdiff.mp k₃).1)
      cases eq; rfl
  rw [card_compl, Fintype.card_fin,card_union_of_disjoint nc.symm] at b
  have cc := card_le_univ (P.missing x ∪ C)
  rw [Fintype.card_fin,card_union_of_disjoint nc.symm] at cc
  have m := missing_card_start f.B.empty ((f.deg x).le.trans (h.cap x))
  rw [f.deg] at m
  have := h.cap x
  unfold X at b
  omega

end
end V6.Joint
