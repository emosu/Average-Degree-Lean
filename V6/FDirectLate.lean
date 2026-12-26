import V6.FDirectEscapeBound
import V6.LateSweep

/-! Separate the conversion of the absence from the two sweeps involving
the edge color. The latter are charged only at their first loss. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Escape
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {V : Type} [Fintype V] {D n : ℕ} {P : Color V D} {x y z t : V}
    {a e g d i j c : Fin D} {A O F : Finset (Fin D)}

private theorem finish_late (tx : t ≠ x) (eg : P.edge y t g) (mi : P.miss t i)
    (ig : i ≠ g) (ji : j ≠ i) (ok : t ∉ Late.lost P x g i j) :
    (P.sweep x i g).miss t g ∧ ((P.sweep x i g).sweep x j g).edge y t i ∧
    ((P.sweep x i g).sweep x j g).miss t j := by
  have mg : (P.sweep x i g).miss t g := by
    by_contra nm
    exact ok (mem_filter.mpr ⟨mem_univ _,tx,mi,.inl nm⟩)
  have mj : ((P.sweep x i g).sweep x j g).miss t j := by
    by_contra nm
    exact ok (mem_filter.mpr ⟨mem_univ _,tx,mi,.inr ⟨mg,nm⟩⟩)
  have off : ¬ P.link i g x t := by
    intro l
    rw [sweep_miss,if_neg (not_not.mpr l)] at mg
    exact mg ⟨_,P.symm eg⟩
  have ei : (P.sweep x i g).edge y t i := by
    apply Color.symm
    rw [sweep_edge,if_pos off,Equiv.swap_apply_left]
    exact P.symm eg
  exact ⟨mg,(sweep_fixed ji.symm ig).mpr ei,mj⟩

theorem late_mixed (hi : i ∈ P.missing x) (hj : j ∈ P.missing x)
    (hg : g ∉ P.missing x) (ji : j ≠ i) :
    Direct.bad P x g i i {i,j} ⊆ Late.lost P x g i j := by
  intro t ht
  obtain ⟨tx,m,w,H,K,e,fg,fi,dis,no⟩ := (mem_filter.mp ht).2
  by_contra ok
  have ig : i ≠ g := by rintro rfl; exact hg hi
  have cv := finish_late tx e m ig ji ok
  refine no ⟨e,⟨m,fi,hi,fi,fun _ => rfl,by simpa [Row.convert,hi] using m⟩,
    ig,.inr (.inr ⟨fg,hg,j,hj,disjoint_left.mp dis (by simp),ji,rfl,?_⟩)⟩
  simpa only [Row.convert,if_pos hi,finish] using cv

theorem late_outer (hi : i ∈ P.missing x) (hj : j ∈ P.missing x)
    (hg : g ∉ P.missing x) (hd : d ∉ P.missing x) (ji : j ≠ i) :
    Direct.bad P x g d i {i,j} ⊆ Direct.hit P x d i ∪ Late.lost (P.sweep x i d) x g i j := by
  intro t ht
  obtain ⟨tx,m,w,H,K,e,fg,fd,dis,no⟩ := (mem_filter.mp ht).2
  by_contra ok
  have gd : g ≠ d := by rintro rfl; exact m ⟨_,P.symm e⟩
  have gi : g ≠ i := by rintro rfl; exact hg hi
  have cv := Direct.off_hit tx hi hd m (fun h => ok (mem_union_left _ h))
  have ee : (P.sweep x i d).edge w t g := (sweep_fixed gi gd).mpr e
  have u := finish_late tx ee cv gi.symm ji (fun h => ok (mem_union_right _ h))
  refine no ⟨e,⟨m,fd,hi,disjoint_left.mp dis (by simp),fun a => (hd a).elim,
    by simpa [Row.convert,hd] using cv⟩,gi.symm,
    .inr (.inr ⟨fg,hg,j,hj,disjoint_left.mp dis (by simp),ji,rfl,?_⟩)⟩
  simpa only [Row.convert,if_neg hd,finish] using u

def tableCost (P : Color V D) (x : V) (e : Fin D) : ℝ :=
  let A := P.missing x
  let O := P.outside x e
  ∑ g ∈ O,
    ((∑ i ∈ A, ∑ j ∈ A.erase i, ((Late.lost P x g i j).card:ℝ)) / ((A.card:ℝ)-1) +
      ∑ d ∈ O.erase g,
        (∑ i ∈ A, ∑ j ∈ A.erase i, ((Late.lost (P.sweep x i d) x g i j).card:ℝ)) /
          ((A.card:ℝ)*(A.card-1)))

end
end V6.DCount.Dispatch
