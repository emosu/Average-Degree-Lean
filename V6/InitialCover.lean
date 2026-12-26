import V6.InitialAllow
import V6.InitialEvents
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {l : V → ℝ} {B : ℝ}
open Row Row.Retain
variable {β : Fin D} {U : Finset (Fin D)}

theorem cover (f : Frame G P x y) (he : P.miss y e) (ea : P.edge y z a)
    (r : UniformWitness P x y a e F)
    (hk : 13 ≤ (P.missing x).card) (hw : w ∈ rows G P z F) :
    ∃ U : Finset (Fin D), U.card ≤ allow P x y z w e ∧
      ∀ t ∈ cells G P x y z w a e F, t ∉ painted P w U →
      (w,t) ∉ specialEdges P x y z a e F →
      G.p D t - 11 ≤ (events P x y z w t F a e).card := by
  obtain ⟨ww,nw⟩ := mem_sdiff.mp hw
  by_cases sp : w=x ∨ w=y
  · exact ⟨∅,by simp,fun t ht _ _ => count_initial f he ea r ww ht (by tauto)⟩
  rw [not_or] at sp
  have zx : z ≠ x := by
    rintro rfl
    exact f.B.empty ⟨_,P.symm ea⟩
  have zy := (adj_ne (P := P) ⟨_,ea⟩).symm
  obtain ⟨β,zw⟩ := ((f.E z w).mpr (mem_N.mp ww)).resolve_right
    (fun k => k.elim (fun m => zx m.1) (fun m => zy m.2))
  have b : Base P x y z w a e β F := ⟨f.B,zx.symm,Ne.symm sp.1,Ne.symm sp.2,ea,zw,he,r,
    fun h => nw (mem_filter.mpr ⟨mem_univ _,β,h,zw⟩)⟩
  obtain ⟨Q,s⟩ := row_choice b hk
  refine ⟨Q,allow_size b s,?_⟩
  intro t ht nu ns
  by_cases ty : t = y
  · exact count_initial f he ea r ww ht (.inr (.inr ty))
  obtain ⟨tx,tz,g,wt,gf,_⟩ := (mem_filter.mp ht).2
  exact count_normal f b (g := g) ⟨tx.symm,Ne.symm ty,tz.symm,wt,gf⟩ s ns
    (fun hg => nu (mem_filter.mpr ⟨mem_univ _,g,hg,wt⟩))

theorem cover_row (f : Frame G P x y) (he : P.miss y e) (ea : P.edge y z a)
    (r : UniformWitness P x y a e F)
    (hk : 13 ≤ (P.missing x).card) (hw : w ∈ rows G P z F)
    (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ B)
    (cap : ∀ t, l t ≤ ((G.p D t - 11 : ℕ):ℝ)) :
    (∑ t ∈ cells G P x y z w a e F, l t) ≤
       (∑ t ∈ cells G P x y z w a e F, ((events P x y z w t F a e).card:ℝ)) +
       (allow P x y z w e:ℝ)*B +
       ∑ t ∈ cells G P x y z w a e F,
         if (w,t) ∈ specialEdges P x y z a e F then l t else 0 := by
  let C := cells G P x y z w a e F
  let S := specialEdges P x y z a e F
  obtain ⟨U,hu,cv⟩ := cover f he ea r hk hw
  have pu : (∑ t ∈ C, if t ∈ painted P w U then l t else 0) ≤ (allow P x y z w e:ℝ)*B :=
    (paint_pay pos ub P w U C).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) ((pos x).trans (ub x)))
  refine le_trans ?_ (add_le_add (add_le_add le_rfl pu) le_rfl)
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  by_cases p : t ∈ painted P w U
  · rw [if_pos p]
    split <;> linarith [pos t, Nat.cast_nonneg (α := ℝ) (events P x y z w t F a e).card]
  rw [if_neg p,add_zero]
  split
  · exact le_add_of_nonneg_left (by positivity)
  · rename_i ns
    rw [add_zero]
    exact (cap _).trans (Nat.cast_le.mpr (cv t ht p ns))

end
end V6.DCount.Initial
