import V6.FailCoverPack
import V6.FailOmitLimit

/-! Pay for a transversal at one failure. Each spoke color affects
at most two selected ends. Last colors use the adaptive omission bound. -/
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

variable {X : Finset (V × V)} {H : Finset (Fin D)} {b : ℕ}

theorem spoke_charge (G : Graph V) (P : Color V D) (z : V) (H : Finset (Fin D))
    (e : Fin D) :
    (∑ w ∈ G.N z, if ∃ β ∈ H, P.edge z w β then 2*(D:ℝ) else 0) ≤
      H.card*(2*(D:ℝ)) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun w => edgeLabel P z w e)
  · intro w hw
    obtain ⟨_,β,hb,ed⟩ := mem_filter.mp hw
    rwa [edgeLabel_eq ed]
  · intro w hw w' hw' eq
    obtain ⟨_,β,_,ed⟩ := mem_filter.mp hw
    obtain ⟨_,β',_,ed'⟩ := mem_filter.mp hw'
    change edgeLabel P z w e = edgeLabel P z w' e at eq
    rw [edgeLabel_eq ed,edgeLabel_eq ed'] at eq
    exact P.det (eq ▸ ed) ed'

theorem selected_spokes (z : V) (H : Finset (Fin D)) :
    (∑ p ∈ q.paths z, if ∃ β ∈ H, P.edge z p.1 β then (D:ℝ) else 0) ≤
      H.card*(2*(D:ℝ)) := by
  rw [q.path_sum z (fun w _ => if ∃ β ∈ H, P.edge z w β then (D:ℝ) else 0)]
  refine le_trans ?_ (spoke_charge G P z H e)
  apply sum_le_sum
  intro w _
  rw [sum_const,nsmul_eq_mul]
  split
  · have n : ((q.pickedEnds z w).card:ℝ) ≤ 2 := by
      exact_mod_cast (q.picked_inj z w).trans (q.picks_size z w)
    exact mul_le_mul_of_nonneg_right n (Nat.cast_nonneg _)
  · simp

theorem selected_last (z : V) (H : Finset (Fin D)) :
    (∑ p ∈ q.paths z, if ∃ g ∈ H, P.edge p.1 p.2 g then (G.p D p.2:ℝ) else 0) ≤
    ∑ w ∈ G.N z, ∑ t ∈ G.N w, if ∃ g ∈ H, P.edge w t g then (G.p D t:ℝ) else 0 := by
  rw [q.path_sum z (fun w t => if ∃ g ∈ H, P.edge w t g then (G.p D t:ℝ) else 0)]
  refine sum_le_sum fun w _ => sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact fun t ht => (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
  · exact fun _ _ _ => ite_nonneg (Nat.cast_nonneg _) le_rfl

theorem hit_charge (cap : ∀ t, L t ≤ G.p D t) (sub : X ⊆ q.paths z)
    (hits : q.hit z X H) (sz : H.card ≤ 2*b) :
    (∑ p ∈ X, L p.2) ≤
      4*b*(D:ℝ) + ∑ w ∈ G.N z, ∑ t ∈ G.N w,
        if ∃ g ∈ H, P.edge w t g then (G.p D t:ℝ) else 0 := by
  have n : (H.card:ℝ) ≤ 2*b := by exact_mod_cast sz
  have s := (q.selected_spokes z H).trans (mul_le_mul_of_nonneg_right n (by positivity))
  rw [show 2*(b:ℝ)*(2*D) = 4*b*D by ring] at s
  refine le_trans ?_ (add_le_add s (q.selected_last z H))
  rw [← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun p _ _ => add_nonneg
    (ite_nonneg (Nat.cast_nonneg _) le_rfl) (ite_nonneg (Nat.cast_nonneg _) le_rfl))
  apply sum_le_sum
  intro p hp
  obtain ⟨_,_,_,zw,wt⟩ := q.path_info (sub hp)
  rcases hits p hp with spoke|last
  · rw [if_pos ⟨_,spoke,zw⟩]
    exact (cap p.2).trans ((Nat.cast_le.mpr (by unfold Graph.p; omega)).trans
      (le_add_of_nonneg_right (ite_nonneg (Nat.cast_nonneg _) le_rfl)))
  · rw [if_pos (show ∃ g ∈ H, P.edge p.1 p.2 g from ⟨_,last,wt⟩)]
    exact (cap p.2).trans (le_add_of_nonneg_left (ite_nonneg (Nat.cast_nonneg _) le_rfl))

theorem family_fee (cap : ∀ t, L t ≤ G.p D t) (E : V → Finset (V × V))
    (sub : ∀ z ∈ q.S, E z ⊆ q.paths z)
    (bound : ∀ z ∈ q.S, q.bounded z (E z) b) :
    ∃ F : V → Finset (Fin D), (∀ z ∈ q.S, (F z).card ≤ 2*b) ∧
      (∑ z ∈ q.S, ∑ p ∈ E z, L p.2) ≤
        4*b*(D:ℝ)*q.S.card + charge G P q.S F := by
  have sel (z : V) : ∃ H : Finset (Fin D), H.card ≤ 2*b ∧ (z ∈ q.S → q.hit z (E z) H) := by
    by_cases hz : z ∈ q.S
    · obtain ⟨H,m,hu⟩ := q.hit_exists (bound z hz)
      exact ⟨H,m,fun _ => hu⟩
    exact ⟨∅,by simp,fun m => (hz m).elim⟩
  choose F sz covers using sel
  refine ⟨F,fun z _ => sz z,?_⟩
  have pre := sum_le_sum fun z hz => q.hit_charge cap (sub z hz) (covers z hz) (sz z)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (q.S.card:ℝ)] at pre
  exact pre

end Data
end
end V6.FailCover
