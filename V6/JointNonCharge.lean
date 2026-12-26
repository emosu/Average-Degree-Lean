import V6.JointNonEdge
import V6.ForcedMean

/-! Inject incidents into the image records. In one coloring, for fixed
u the two edges of color a recover v. In particular the local budget
at v is paid only once for each image pair (i,u). -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} {D : ℕ} {P Q B : Color V D} {x y z u v w t : V}
  {R I H : Finset (Fin D)} {a g c d i j b : Fin D}

namespace Image

def target (P : Color V D) (x y u : V) : V :=
  if h : ∃ v a, P.edge y u a ∧ P.edge x v a then h.choose else u

theorem target_eq (yu : P.edge y u a) (xv : P.edge x v a) : target P x y u = v := by
  have p : ∃ v a, P.edge y u a ∧ P.edge x v a := ⟨v,a,yu,xv⟩
  rw [target,dif_pos p]
  obtain ⟨b,yb,xb⟩ := p.choose_spec
  rw [P.uniq yb yu] at xb
  exact P.det xb xv

def charge (W : Color V D → V → Fin D → ℝ) (Q : Color V D)
    (x y : V) (i g : Fin D) (u : V) :=
  if Q.miss u i then W Q (target Q x y u) g else 0

variable [Fintype V]
variable {E : Finset (V × Fin D)} {wgt : V × Fin D → ℝ} {W : Color V D → V → Fin D → ℝ}

/-- The argument only uses the existence of a suitable i at each
incidence. No restriction depends on how i was selected. -/
theorem point (h : P.Blank x y) (Q : Space P x y)
    (pos : ∀ Q : Space P x y, ∀ v g, 0 ≤ W Q.val v g)
    (send : ∀ p ∈ E, ∃ u a i, Nonregular Q.val x y u p.1 R a p.2 i ∧
      wgt p ≤ W (Q.val.sweep x i p.2) p.1 p.2) :
    (∑ p ∈ E, wgt p) ≤
      ∑ i ∈ P.missing x, ∑ g, ∑ u ∈ P.allNbr x y y,
        charge W (Q.val.sweep x i g) x y i g u := by
  let T := P.missing x ×ˢ ((univ : Finset (Fin D)) ×ˢ P.allNbr x y y)
  let f (p : Fin D × Fin D × V) :=
    charge W (Q.val.sweep x p.1 p.2.1) x y p.1 p.2.1 p.2.2
  have blank := h.transfer Q.property.1
  have find (p : V × Fin D) (hp : p ∈ E) :
      ∃ r ∈ T, r.2.1 = p.2 ∧ p.1 = target (Q.val.sweep x r.1 r.2.1) x y r.2.2 ∧
        wgt p ≤ f r := by
    obtain ⟨u,a,i,s,pay⟩ := send p hp
    have hi := mem_missing.mpr ((Q.property.2.1 i).mp (mem_missing.mp (mem_sdiff.mp s.free).1))
    have ux : u ≠ x := by rintro rfl; exact blank.empty ⟨a,Q.val.symm s.yu⟩
    have uy := (adj_ne (P := Q.val) ⟨a,s.yu⟩).symm
    have hu : u ∈ P.allNbr x y y := mem_filter.mpr
      ⟨mem_univ _,.inl ((Q.property.1 y u).mp ⟨a,s.yu⟩),ux,uy⟩
    have eq := target_eq s.edges.1 s.edges.2
    refine ⟨(i,p.2,u),mem_product.mpr ⟨hi,mem_product.mpr ⟨mem_univ _,hu⟩⟩,rfl,eq.symm,?_⟩
    simpa only [f,charge,if_pos (s.missing blank),eq] using pay
  let idx (p : V × Fin D) := if hp : p ∈ E then (find p hp).choose else (p.2,p.2,p.1)
  have spec (p : V × Fin D) (hp : p ∈ E) :
      idx p ∈ T ∧ (idx p).2.1 = p.2 ∧
        p.1 = target (Q.val.sweep x (idx p).1 (idx p).2.1) x y (idx p).2.2 ∧
        wgt p ≤ f (idx p) := by
    simpa only [idx,dif_pos hp] using (find p hp).choose_spec
  have inj : Set.InjOn idx E := by
    intro p hp q hq eq
    obtain ⟨_,cg,pv,_⟩ := spec p hp
    obtain ⟨_,dg,qv,_⟩ := spec q hq
    change idx p = idx q at eq
    rw [eq] at cg pv
    exact Prod.ext (pv.trans qv.symm) (cg.symm.trans dg)
  have sub : E.image idx ⊆ T := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact (spec _ hp).1
  calc
    _ ≤ ∑ p ∈ E, f (idx p) := sum_le_sum fun p hp => (spec p hp).2.2.2
    _ = ∑ r ∈ E.image idx, f r := (sum_image inj).symm
    _ ≤ ∑ r ∈ T, f r := by
      refine sum_le_sum_of_subset_of_nonneg sub ?_
      rintro ⟨i,g,u⟩ ht _
      have hi := mem_missing.mp (mem_product.mp ht).1
      unfold f charge
      split
      · exact pos (step h hi g Q) _ _
      · exact le_rfl
    _ = _ := by simp only [T,sum_product,f]

end Image
end
end V6.Joint