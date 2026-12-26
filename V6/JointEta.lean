import V6.JointFirst
import V6.ForcedMean
import V6.LowSquareBase

/-! In the unbounded range only eta is charged. Every destination sees
all inside colors. Sweeping eta against each inside color gives disjoint
image classes at a fixed neighbor. -/
namespace V6.Joint
open Color Graph Graph.Chain Real Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P Q : Color V D} {x y u v w t : V}
  {R I : Finset (Fin D)} {a g e i : Fin D}

def etaMissing (G : Graph V) (P : Color V D) (x y : V) (e : Fin D) (j : ℕ) :=
  (primed G P x y e false (P.missing x) j).filter fun v => P.miss v e

namespace Eta

def single (G : Graph V) (P : Color V D) (x : V) (e c : Fin D) :=
  (G.N x).filter fun v => P.missing v ∩ insert e (P.missing x) = {c}

theorem disjoint_count (G : Graph V) (P : Color V D) (x : V) (e : Fin D) (A : Finset (Fin D)) :
    (∑ c ∈ A, (single G P x e c).card) ≤ G.deg x := by
  rw [← card_sigma,Graph.deg]
  apply card_le_card_of_injOn (fun p => p.2)
  · exact fun _ hp => (mem_filter.mp (mem_sigma.mp hp).2).1
  · rintro ⟨c,v⟩ hp ⟨d,w⟩ hq eq
    change v = w at eq
    subst w
    have q := (mem_filter.mp (mem_sigma.mp hp).2).2
    have r := (mem_filter.mp (mem_sigma.mp hq).2).2
    have cd : c = d := singleton_inj.mp (q.symm.trans r)
    subst d
    rfl

theorem properties (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hv : v ∈ etaMissing G P x y e j) :
    v ∈ G.N x ∧ v ≠ x ∧ v ≠ y ∧ P.miss v e ∧ ∀ i ∈ P.missing x, P.sees v i := by
  obtain ⟨vp,m⟩ := mem_filter.mp hv
  obtain ⟨a,ea,_⟩ := candidate_iff.mp (mem_filter.mp (mem_filter.mp vp).1).1
  exact ⟨mem_N.mpr ((f.E _ _).mp (.inl ⟨a,ea⟩)),(adj_ne (P := P) ⟨a,ea⟩).symm,
    fun eq => f.B.empty ⟨a,eq ▸ ea⟩,m,fun _ k => present h f he vp (mem_missing.mp k)⟩

theorem identity (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e) (j : ℕ) :
    etaMissing G P x y e j ⊆ single G P x e e := by
  intro v hv
  obtain ⟨vx,_,_,m,see⟩ := properties h f he hv
  refine mem_filter.mpr ⟨vx,Subset.antisymm ?_
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_missing.mpr m,mem_insert_self _ _⟩))⟩
  intro c hc
  obtain ⟨cm,ca⟩ := mem_inter.mp hc
  exact mem_singleton.mpr ((mem_insert.mp ca).resolve_right
    (fun t => mem_missing.mp cm (see _ t)))

theorem switched (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (hi : i ∈ P.missing x) (j : ℕ) :
    etaMissing G P x y e j ⊆ single G (P.sweep x i e) x e i := by
  intro v hv
  obtain ⟨vx,nx,ny,m,see⟩ := properties h f he hv
  have mi := mem_missing.mp hi
  have ne : ¬ P.miss x e := fun me => f.B.block.disj f.B.ne f.B.empty me he
  have off : ¬ P.link i e x v := by
    intro l
    have ye := endpoint_of mi ne ⟨f.B.ne.symm,f.B.block.linked f.B.ne f.B.empty mi he,.inr he⟩
    have ve := endpoint_of mi ne ⟨nx,l,.inr m⟩
    exact ny (Option.some.inj (ve.symm.trans ye))
  refine mem_filter.mpr ⟨vx,?_⟩
  rw [star_sweep]
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    (mem_inter.mpr ⟨mem_missing.mpr ((off_path off).2.mpr m),mem_insert_of_mem hi⟩))
  intro c hc
  obtain ⟨cm,ca⟩ := mem_inter.mp hc
  apply mem_singleton.mpr
  by_contra ci
  have miss := mem_missing.mp cm
  rcases mem_insert.mp ca with rfl|cx
  · exact (off_path off).1.mp miss (see _ hi)
  · have ce : c ≠ e := fun eq => ne (eq ▸ mem_missing.mp cx)
    rw [sweep_miss,Equiv.swap_apply_of_ne_of_ne ci ce,ite_self] at miss
    exact miss (see _ cx)

theorem one_color (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (j : ℕ) (c : Fin D) (hc : c ∈ insert e (P.missing x)) :
    (∑ Q : Space P x y, ((etaMissing G Q.val x y e j).card:ℝ)) ≤
      ∑ Q : Space P x y, ((single G Q.val x e c).card:ℝ) := by
  rcases mem_insert.mp hc with rfl|ci
  · exact sum_le_sum fun Q _ => Nat.cast_le.mpr (card_le_card
      (identity h (LowSquare.sample f Q) ((Q.property.2.2 _).mpr he) j))
  · refine le_trans ?_ (Equiv.sum_comp (perm f.B (mem_missing.mp ci) e)
      (fun Q => ((single G Q.val x e c).card:ℝ))).le
    exact sum_le_sum fun Q _ => Nat.cast_le.mpr (card_le_card
      (switched h (LowSquare.sample f Q) ((Q.property.2.2 _).mpr he)
        (mem_missing.mpr ((Q.property.2.1 _).mpr (mem_missing.mp ci))) j))

end Eta

theorem eta_mean (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e) (j : ℕ) :
    mean (fun Q : Space P x y => ((etaMissing G Q.val x y e j).card:ℝ)) ≤
      (G.deg x:ℝ) / ((P.missing x).card+1) := by
  have ne : e ∉ P.missing x :=
    fun m => f.B.block.disj f.B.ne f.B.empty (mem_missing.mp m) he
  have b := sum_le_sum (s := insert e (P.missing x)) (Eta.one_color h f he j)
  rw [sum_const,nsmul_eq_mul,card_insert_of_not_mem ne,Nat.cast_add,Nat.cast_one,sum_comm] at b
  have bound (Q : Space P x y) :
      (∑ c ∈ insert e (P.missing x), ((Eta.single G Q.val x e c).card:ℝ)) ≤ (G.deg x:ℝ) :=
    by exact_mod_cast Eta.disjoint_count G Q.val x e (insert e (P.missing x))
  have p := b.trans (sum_le_sum (fun Q _ => bound Q))
  rw [sum_const,nsmul_eq_mul,card_univ] at p
  have fp : (0:ℝ) < Fintype.card (Space P x y) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mean,div_le_div_iff₀ fp (by positivity),mul_comm,mul_comm (G.deg x:ℝ)]
  exact p

end
end V6.Joint