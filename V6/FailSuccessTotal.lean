import V6.FailSuccess
import V6.FailCoverHitMean

/-! Split all selected paths according to the actual mass of usable
successes. Membership in the high-mass family already implies that the
terminal has deficiency at least εD. -/
namespace V6.FailCover
open Color Graph Graph.Chain Finset Loss Real FailOmit FailSelect DCount.Initial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l k : ℕ} {P : Color V D} {G : Graph V}
  {x y z t w : V} {a e d β g : Fin D} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R : Finset (Fin D)} {p : V × V}

namespace Data
open FailDraw
variable (q : Data G P x y e false R l) {ε : ℝ}

def successTotal := ∑ z ∈ q.S, ∑ p ∈ q.paths z, q.successMass z p

def busy (ε : ℝ) (z : V) := (q.paths z).filter fun p => ε*D ≤ q.successMass z p

theorem success_nonneg (hk : 2 ≤ (P.missing x).card) (z : V) (p : V × V) :
    0 ≤ q.successMass z p := by
  unfold successMass successes
  exact sum_nonneg fun _ _ => avg_nonneg hk fun _ _ _ _ => by split <;> norm_num

theorem success_le (hk : 2 ≤ (P.missing x).card) (hp : p ∈ q.paths z) :
    q.successMass z p ≤ G.p D p.2 := by
  obtain ⟨_,term,_⟩ := q.active_path hp
  have card : (P.missing p.2).card = G.p D p.2 := by
    rw [missing_card_other term.xt.symm term.yt.symm,q.frame.deg,Graph.p]
  unfold successMass successes
  rw [← card,show ((P.missing p.2).card:ℝ) =
    ∑ d, if d ∈ P.missing p.2 then (1:ℝ) else 0 by simp]
  refine sum_le_sum fun d _ => ?_
  rw [← avg_const hk (if d ∈ P.missing p.2 then (1:ℝ) else 0)]
  refine avg_mono hk fun i _ j _ => ?_
  split
  · next u => exact le_of_eq (if_pos (mem_missing.mpr u.1.miss)).symm
  · exact ite_nonneg zero_le_one le_rfl

theorem busy_large (hk : 2 ≤ (P.missing x).card) (hp : p ∈ q.busy ε z) :
    ε*D ≤ (G.p D p.2:ℝ) :=
  (mem_filter.mp hp).2.trans (q.success_le hk (mem_filter.mp hp).1)

theorem path_count (h : G.Critical D) (z : V) : (q.paths z).card ≤ 2*D := by
  have s := q.path_sum z (fun _ _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at s
  have le : ((q.paths z).card:ℝ) ≤ 2*D := by
    rw [s,mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap z)) (by norm_num))
    rw [Graph.deg,← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro w _
    exact_mod_cast (q.picked_inj z w).trans (q.picks_size z w)
  exact_mod_cast le

theorem success_split (h : G.Critical D) (hk : 2 ≤ (P.missing x).card) (he : 0 < ε) :
    q.successTotal ≤ (∑ z ∈ q.S, ∑ p ∈ q.busy ε z, (G.p D p.2:ℝ)) + 2*ε*(D:ℝ)^3 := by
  have step (z : V) : (∑ p ∈ q.paths z, q.successMass z p) ≤
      (∑ p ∈ q.busy ε z, (G.p D p.2:ℝ)) + 2*ε*(D:ℝ)^2 := by
    rw [← sum_filter_add_sum_filter_not (q.paths z) (fun p => ε*D ≤ q.successMass z p)]
    refine add_le_add (sum_le_sum fun p m => q.success_le hk (mem_filter.mp m).1) ?_
    have sz : (((q.paths z).filter (fun p => ¬ ε*D ≤ q.successMass z p)).card:ℝ) ≤ 2*D := by
      exact_mod_cast (card_le_card (filter_subset _ _)).trans (q.path_count h z)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right sz (by positivity : 0 ≤ ε*D)).trans_eq
      (show 2*(D:ℝ)*(ε*D) = 2*ε*D^2 by ring))
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p m => le_of_not_ge (mem_filter.mp m).2
  have s := sum_le_sum (s := q.S) fun z _ => step z
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at s
  exact s.trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (q.card h)) (by positivity)).trans_eq (by ring)))

end Data
end
end V6.FailCover
