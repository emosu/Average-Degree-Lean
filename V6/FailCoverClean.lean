import V6.FailCoverPack
import V6.ArmsBase

/-! Filtering a packed family by the shared list eliminates at most one
path per prohibited color. Recover the required inequalities of sites
from the actual selected walks. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

namespace Data
variable (q : Data G P x y e fixed R l)

variable {E : Finset (V × V)} {p' : V × V}

def clean (z : V) (E : Finset (V × V)) (B : Finset (Fin D)) :=
  E.filter fun p => Disjoint (q.colors z p) B

omit [Fintype V] in
theorem clean_card (pack : q.packed z E) (B : Finset (Fin D)) :
    E.card ≤ (q.clean z E B).card + B.card := by
  let F (g : Fin D) := E.filter fun p => g ∈ q.colors z p
  have fs (g) : (F g).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp p' hp'
    exact of_not_not fun ne => disjoint_left.mp
      (pack p (mem_filter.mp hp).1 p' (mem_filter.mp hp').1 ne)
      (mem_filter.mp hp).2 (mem_filter.mp hp').2
  have size : (B.biUnion F).card ≤ B.card := by
    exact card_biUnion_le.trans ((sum_le_sum (s := B) fun g _ => fs g).trans_eq (by simp))
  have sub : E ⊆ q.clean z E B ∪ B.biUnion F := by
    intro p hp
    by_cases ok : Disjoint (q.colors z p) B
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,ok⟩)
    rw [disjoint_left] at ok
    push_neg at ok
    obtain ⟨g,hg,gb⟩ := ok
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,gb,mem_filter.mpr ⟨hp,hg⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left size _))

omit [Fintype V] in
theorem middle_inj (pack : q.packed z E) : Set.InjOn Prod.fst (E : Set (V × V)) := by
  intro p hp p' hp' same
  by_contra ne
  have eq : edgeLabel P z p.1 e ∈ q.colors z p' := by
    rw [same]
    exact mem_insert_self _ _
  exact disjoint_left.mp (pack p hp p' hp' ne) (mem_insert_self _ _) eq

theorem active_path (hp : p ∈ q.paths z) :
    Base P x y z p.1 (q.A z) e (edgeLabel P z p.1 e) fixed R (q.W z) (l+1) ∧
    Row.Retain.Terminal P x y z p.1 p.2 (q.omitSet z) (edgeLabel P p.1 p.2 e) ∧
    Survive P x y z p.1 p.2 (q.A z) e (edgeLabel P z p.1 e) fixed R
      (q.W z) (edgeLabel P p.1 p.2 e) := by
  obtain ⟨_,a,_,_,wt⟩ := q.path_info hp
  obtain ⟨s,t,_,t₀,f⟩ := q.picked (mem_filter.mp a).2
  have eq := P.det t₀.edge wt
  subst t
  exact ⟨s,t₀,f⟩

theorem pair_sites (hp : p ∈ q.paths z) (hq : p' ∈ q.paths z)
    (ww : p.1 ≠ p'.1) (tu : p.2 ≠ p'.1) (ut : p'.2 ≠ p.1) :
    Arms.Sites x y z p.1 p'.1 p.2 p'.2 := by
  obtain ⟨s,b,_⟩ := q.active_path hp
  obtain ⟨s',b',_⟩ := q.active_path hq
  exact ⟨s.blank.ne,s.xz,s.xw,s'.xw,b.xt,b'.xt,adj_ne ⟨_,s.yz⟩,
    s.yw,s'.yw,b.yt,b'.yt,adj_ne ⟨_,s.zw⟩,adj_ne ⟨_,s'.zw⟩,b.zt,b'.zt,
    ww,adj_ne ⟨_,b.edge⟩,ut.symm,tu.symm,adj_ne ⟨_,b'.edge⟩⟩

end Data
end
end V6.FailCover
