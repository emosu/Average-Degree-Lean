import V6.AsCrossCap
import V6.AsCrossMix

/-! The load given to a root expands into its mixed walk terms.
The bound on the endpoint square then uses only the three membership
and domination properties of the two path families. -/
namespace V6.Asym
open Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x t : V}


def P₀ (G : Graph V) (D M : ℕ) (H U : V → V → ℝ) (t : V) :=
  P' G D M H t + E G D M U t / 2 + Q G D t

theorem expand_J (G : Graph V) (D : ℕ) (b : V → ℝ) (t : V) :
    T2 G D (fun z => b z * ell G D z + R G D z) t =
      (∑ x ∈ roots G D, b x * Jx G D x t) + T2 G D (R G D) t := by
  have point (z : V) : b z * ell G D z =
      ∑ x ∈ roots G D, b x * (if z = x then ell G D z else 0) := by
    by_cases hz : z ∈ roots G D
    · simp only [mul_ite,mul_zero,sum_ite_eq,if_pos hz]
    simp only [mul_ite,mul_zero,sum_ite_eq,if_neg hz,ell_zero hz]
  simp only [Jx,T2,sum_add_distrib,add_div,← mul_div_assoc,← sum_div]
  congr 2
  simp_rw [point,mul_sum]
  rw [sum_comm (s:=roots G D)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem expand_load (G : Graph V) (D M : ℕ) (x t : V) :
    T2 G D (load G D M x) t =
      (∑ z ∈ roots G D, a G D M x z*Jx G D z t) + T2 G D (R G D) t :=
  expand_J G D _ t

theorem expand_all (G : Graph V) (D : ℕ) (t : V) :
    T2 G D (FailWalk.loadWeight G D) t =
      (∑ x ∈ roots G D, Jx G D x t) + T2 G D (R G D) t := by
  have u := expand_J G D (fun _ => 1) t
  simp only [one_mul] at u
  exact (congrArg (fun f => T2 G D f t) (funext fun z => add_comm (R G D z) (ell G D z))).trans u

variable {H U : V → V → ℝ} (M : ℕ) (h : G.Critical D)
    (hp : ∀ x ∈ roots G D, ∀ t, 0 ≤ H x t)
    (up : ∀ x ∈ roots G D, ∀ t, 0 ≤ U x t)
    (sub : ∀ x ∈ roots G D, ∀ t, H x t + U x t ≤ Jx G D x t)

include h hp up sub

theorem cross (t : V) :
    P' G D M H t ^ 2 + P' G D M H t * E G D M U t + 2 * P' G D M H t * Q G D t ≤
      ∑ x ∈ roots G D, v G D M x ^ 2 * H x t * T2 G D (load G D M x) t := by
  simp_rw [expand_load]
  refine cross_point _ (v G D M) (j G D M) (fun x => H x t) (fun x => U x t)
    (fun x => Jx G D x t) _ (11/40) _ (fun x hx => v_pos h hx M)
    (fun x hx => le_trans (by norm_num [Weights.vf]) (ranges h hx M).1)
    (fun x hx => hp x hx t) (fun x hx => up x hx t) ?_ (fun x hx => sub x hx t)
    (fun x hx z hz => max_le (le_max_right _ _) (a_bounds h hx hz M).1)
    (fun x hx z hz => (a_bounds h hx hz M).2.2)
  exact FailOmit.T2_pos G D (R_nonneg G D) t

theorem P₀_bound (t : V) :
    P₀ G D M H U t ≤ 2*T2 G D (FailWalk.loadWeight G D) t := by
  rw [P₀,P',E,Q,expand_all,sum_div,← sum_add_distrib,mul_add,mul_sum]
  refine add_le_add (sum_le_sum fun x hx => ?_) (mul_le_mul_of_nonneg_right
    (by norm_num) (FailOmit.T2_pos G D (R_nonneg G D) t))
  have u := ranges h hx M
  have p := mul_le_mul_of_nonneg_right u.2.1 (hp x hx t)
  have q := mul_le_mul_of_nonneg_right u.2.2.2.1 (up x hx t)
  unfold Weights.vf at q
  linarith only [p,q,sub x hx t,up x hx t]

theorem energy_cross (W : V → ℝ) :
    (∑ x ∈ roots G D, ∑ t, (H x t * (2*v G D M x * W t -
      v G D M x^2 * T2 G D (load G D M x) t) + j G D M x * U x t * W t)) +
      (∑ t, 2 * W t * Q G D t) - (∑ t, (E G D M U t / 2 + Q G D t)^2) ≤
    Uni.energy W (P₀ G D M H U) := by
  rw [sum_comm,← sum_add_distrib,← sum_sub_distrib,Uni.energy]
  refine sum_le_sum fun t _ => ?_
  have b := cross M h hp up sub t
  have eq : (∑ x ∈ roots G D, (H x t * (2*v G D M x * W t -
      v G D M x^2 * T2 G D (load G D M x) t) + j G D M x * U x t * W t)) =
      2 * W t * P' G D M H t -
        (∑ x ∈ roots G D, v G D M x^2 * H x t * T2 G D (load G D M x) t) +
        E G D M U t * W t := by
    rw [P',E,mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq,P₀]
  linarith only [b]

end
end V6.Asym
