import V6.JointDropBase
import V6.JointNonCost
import V6.JointUncount

/-! Local payment for a nonregular edge. The same stored pair (v,g)
can contribute only once, by uniqueness of its other endpoint. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z w t v u : V} {d h e : Fin D} {E : Finset (V × V)}
variable {fixed : Bool} {I : Finset (Fin D)} {l : ℕ}

variable {a g : Fin D} {C R : Finset (Fin D)} {j n b r : ℕ}

def nonCost (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) : ℝ :=
  if fixed then ∑ p ∈ nonEdges G P x y e I l, Image.edgePay G (L₀ G D) P p.1 p.2 else 0

def nonLocal (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) (v t : V) : ℝ :=
  if fixed = true ∧ ∃ g, P.edge v t g ∧ (v,g) ∈ nonEdges G P x y e I l then L₀ G D t else 0

theorem nonLocal_nonneg (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) (v t : V) :
    0 ≤ nonLocal G P x y e fixed I l v t :=
  ite_nonneg (L₀_nonneg G D t) le_rfl

theorem nonCost_nonneg (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) :
    0 ≤ nonCost G P x y e fixed I l :=
  ite_nonneg (sum_nonneg fun p _ => Image.edge_pos G P (L₀ G D) (L₀_nonneg G D) p.1 p.2) le_rfl

theorem nonLocal_eq (f : Frame G P x y) (room : Room P x I R fixed l b r n)
    (sup : ∀ c ∈ C, Supply P x y c R fixed j n r)
    (hv : v ∈ primed G P x y e fixed I l) (tx : t ≠ x) (xv : P.edge x v a)
    (vt : P.edge v t g) (gone : g ∉ dropColors P x e fixed)
    (nr : ¬ regular P x y v fixed I l g) (md : P.miss t d)
    (free : d ∉ insert a (dropColors P x e fixed)) (ok : d ∉ unc P x t C R) :
    nonLocal G P x y e fixed I l v t = L₀ G D t := by
  have ga : g ≠ a := by
    rintro rfl
    exact tx (P.det vt (P.symm xv))
  have ge : g ≠ e := by
    rintro rfl
    exact gone (by cases fixed <;> simp [dropColors])
  have hc := (mem_filter.mp (mem_filter.mp hv).1).1
  have hf := (nonregular_fixed f.B hc xv ga ge nr).1
  subst fixed
  simp only [dropColors, if_true, mem_insert, not_or] at gone free
  have lab : d ∈ counts P x t e R true {a} C :=
    (label_cases md free.2.1 (by simpa using free.1) (fun _ => free.2.2)).resolve_right ok
  have many := counted_many room sup tx lab
  simp only [Many,if_true] at many
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (targets P x t d R true j n).card by omega)
  obtain ⟨ir,_,offer⟩ := mem_filter.mp hi
  have im := room.sub ir
  have can := reassign_of_offer (mem_inter.mpr ⟨ir,im⟩) gone.2
    (show a ∉ P.missing x from fun m => mem_missing.mp m ⟨_,xv⟩) free.2.2
    (fun eq => md ⟨_,eq.symm ▸ P.symm vt⟩) free.1 offer
    (by have := room.budget; omega)
  rw [(room.fixed_size rfl).1] at can
  exact if_pos ⟨rfl,g,vt,mem_filter.mpr ⟨mem_univ _,hv,ge,gone.2,nr,t,a,tx,vt,xv,can⟩⟩

theorem nonLocal_sum (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (fixed : Bool) (I : Finset (Fin D)) (l : ℕ) :
    (∑ v ∈ primed G P x y e fixed I l, ∑ t ∈ (G.N v).erase x,
      nonLocal G P x y e fixed I l v t) ≤ nonCost G P x y e fixed I l := by
  cases fixed
  · simp [nonLocal,nonCost]
  let E := nonEdges G P x y e I l
  let F (p : V × Fin D) := if p ∈ E then Image.edgePay G (L₀ G D) P p.1 p.2 else 0
  have hn (p) : 0 ≤ F p :=
    ite_nonneg (Image.edge_pos G P _ (L₀_nonneg G D) _ _) le_rfl
  have eq : nonCost G P x y e true I l = ∑ p, F p := by
    unfold F
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,nonCost,if_pos rfl]
  rw [eq,Fintype.sum_prod_type]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (primed G P x y e true I l))
    (fun _ _ _ => sum_nonneg fun _ _ => hn _))
  apply sum_le_sum
  intro v hv
  have small : Tp G D v ≤ Real.log D := ((mem_filter.mp hv).2 rfl).2
  let B (t : V) (g : Fin D) :=
    if (v,g) ∈ E then (if P.edge v t g then L₀ G D t else 0) else 0
  have pos (t g) : 0 ≤ B t g := ite_nonneg (ite_nonneg (L₀_nonneg G D t) le_rfl) le_rfl
  refine le_trans (b := ∑ t ∈ (G.N v).erase x, ∑ g, B t g) ?_ ?_
  · apply sum_le_sum
    intro t _
    unfold nonLocal
    split
    · next h =>
        obtain ⟨_,g,vt,m⟩ := h
        have q : (v,g) ∈ E := m
        have r : L₀ G D t = B t g := by simp [B,q,vt]
        rw [r]
        exact single_le_sum (fun i _ => pos t i) (mem_univ g)
    · exact sum_nonneg fun g _ => pos t g
  rw [sum_comm]
  apply sum_le_sum
  intro g _
  refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset x (G.N v))
    (fun t _ _ => pos t g)) ?_
  by_cases m : (v,g) ∈ E
  · simp only [B,m,if_true,F,Image.edgePay,small,le_refl]
  · simp [B,F,m]

end
end V6.Joint
