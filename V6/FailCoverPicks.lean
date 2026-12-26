import V6.FailCoverCount

/-! Select at most two last colors on each ordinary row. Empty choices
are used on direct-test rows. -/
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

def large (z w : V) := (q.ends z w).filter fun t => (log D)^2 < (G.p D t:ℝ)

def eligible (z w : V) := (q.large z w).erase y

def active (z w : V) : Prop :=
  Base P x y z w (q.A z) e (edgeLabel P z w e) fixed R (q.W z) (l+1)

def picks (z w : V) : Finset (Fin D) :=
  if b : q.active z w then
    Classical.choose (Base.select_large b (q.eligible z w)) else ∅

theorem selection (s : q.active z w) :
    Selected P x y z w (q.A z) e (edgeLabel P z w e) fixed R (q.W z)
      (q.eligible z w) (q.picks z w) := by
  rw [picks,dif_pos s]
  exact (Classical.choose_spec (Base.select_large s (q.eligible z w))).1

theorem picks_size (z w : V) : (q.picks z w).card ≤ 2 := by
  by_cases s : q.active z w
  · exact (q.selection s).size
  simp [picks,s]

theorem picks_ready (rd : Row.Retain.Ready P x e (edgeLabel P z w e)) :
    (q.picks z w).card ≤ 1 := by
  by_cases s : q.active z w
  · exact (q.selection s).initial rd
  simp [picks,s]

theorem picked (hg : g ∈ q.picks z w) :
    q.active z w ∧ ∃ t ∈ q.eligible z w,
      Row.Retain.Terminal P x y z w t (q.omitSet z) g ∧
      Survive P x y z w t (q.A z) e (edgeLabel P z w e) fixed R (q.W z) g := by
  have s : q.active z w := by
    by_contra ns
    simp [picks,ns] at hg
  exact ⟨s,mem_retained.mp ((q.selection s).sub hg)⟩

def pickedEnds (z w : V) := (q.large z w).filter fun t => edgeLabel P w t e ∈ q.picks z w

def pickedRow (L : V → ℝ) (z w : V) := ∑ t ∈ q.pickedEnds z w, L t

def pickedCost (L : V → ℝ) := ∑ z ∈ q.S, ∑ w ∈ G.N z, q.pickedRow L z w

theorem picked_inj (z w : V) : (q.pickedEnds z w).card ≤ (q.picks z w).card := by
  apply card_le_card_of_injOn (fun t => edgeLabel P w t e)
  · exact fun _ h => (mem_filter.mp h).2
  intro t a u b eq
  have et := (live_info (mem_filter.mp (mem_filter.mp a).1).1).2.2.2.2.1
  have eu := (live_info (mem_filter.mp (mem_filter.mp b).1).1).2.2.2.2.1
  change edgeLabel P w t e = edgeLabel P w u e at eq
  rw [eq] at et
  exact P.det et eu

theorem picked_bound (h : G.Critical D) (hn : 0 ≤ α) (ha : ∀ t, L t ≤ α*D) :
    q.pickedCost L ≤ 2*α*(D:ℝ)^2*q.S.card := by
  have per (z w : V) : q.pickedRow L z w ≤ 2*(α*D) := by
    have pre := sum_le_card_nsmul (q.pickedEnds z w) L (α*D) (fun t _ => ha t)
    rw [nsmul_eq_mul] at pre
    have n : ((q.pickedEnds z w).card:ℝ) ≤ 2 := by
      exact_mod_cast (q.picked_inj z w).trans (q.picks_size z w)
    exact pre.trans (mul_le_mul_of_nonneg_right n (by positivity))
  unfold pickedCost
  rw [mul_comm _ (q.S.card:ℝ),← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro z _
  have s := sum_le_card_nsmul (G.N z) (q.pickedRow L z) _ (fun w _ => per z w)
  rw [nsmul_eq_mul] at s
  refine s.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap z))
    (by positivity)).trans_eq ?_)
  ring

end Data
end
end V6.FailCover
