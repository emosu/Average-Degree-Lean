import V6.AsAuxBase
import V6.AsBlankBase
import V6.AsUpperT

/-! Charging the discarded neighbors globally. A dirty vertex has
either large deficiency or large average neighboring deficiency. -/
namespace V6.Asym
open Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D M : ℕ} {G : Graph V} {x t : V}


variable {ε : ℝ}

theorem dirty_local (G : Graph V) (D : ℕ) (x : V) :
    spot D (dirty G D x) * Real.log D ≤
      T G D (fun y => (G.p D y:ℝ) + Joint.Tp G D y) x := by
  have tp (y : V) : 0 ≤ Joint.Tp G D y := div_nonneg
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [spot,div_mul_eq_mul_div,T]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show dirty G D x ⊆ G.N x
    from filter_subset _ _) (fun y _ _ => add_nonneg (Nat.cast_nonneg _) (tp y)))
  refine sum_le_sum fun y hy => ?_
  have bad := (mem_filter.mp hy).2
  by_cases hp : (G.p D y:ℝ) ≤ Real.log D
  · exact (not_le.mp (fun u => bad ⟨hp,u⟩)).le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact (not_le.mp hp).le.trans (le_add_of_nonneg_right (tp y))

theorem dirty_total (h : G.Critical D) (hd : 20 ≤ D) :
    (∑ x, spot D (dirty G D x)) ≤ 24*Fintype.card V/Real.log D := by
  have lp : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  rw [le_div_iff₀ lp,sum_mul]
  have tp (y : V) : 0 ≤ Joint.Tp G D y := div_nonneg
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (sum_le_sum (s:=univ) fun x _ => dirty_local G D x).trans
    ((T_mass_le h (fun y => add_nonneg (Nat.cast_nonneg _) (tp y))).trans ?_)
  have a : (∑ y, Joint.Tp G D y) ≤ ∑ y, (G.p D y:ℝ) :=
    T_mass_le h (fun y => Nat.cast_nonneg _)
  rw [sum_add_distrib]
  linarith only [sum_deficit h,a]

theorem sum_slack (M : ℕ) (h : G.Critical D) (hd : 20 ≤ D) (ep : 0 ≤ ε) :
    (∑ x, (G.p D x:ℝ)*slack G D M ε x) ≤
      (24*ε + 24*M/Real.log D)*Fintype.card V := by
  have point (x : V) : (G.p D x:ℝ)*slack G D M ε x ≤
      (G.p D x:ℝ)*(2*ε) + M*spot D (dirty G D x) := by
    rw [slack,mul_add]
    refine add_le_add le_rfl ?_
    have p : 0 ≤ spot D (dirty G D x) := by unfold spot; positivity
    split
    · rename_i hm
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) p
    rw [mul_zero]
    positivity
  refine (sum_le_sum (s:=univ) fun x _ => point x).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_right (sum_deficit h) (by positivity : 0 ≤ 2*ε))
    (mul_le_mul_of_nonneg_left (dirty_total h hd) (Nat.cast_nonneg (α:=ℝ) M))).trans_eq ?_
  ring

theorem R_slack (M : ℕ) (h : G.Critical D) (hd : 20 ≤ D) (ep : 0 ≤ ε) :
    (∑ x, R G D x * slack G D M ε x) ≤ (24*ε + 24*M/Real.log D)*Fintype.card V :=
  (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (Aux.R_bounds G D x).2.1 (slack_nn G D M ep x)).trans (sum_slack M h hd ep)

theorem ell_le_p (hd : 20 ≤ D) (G : Graph V) (x : V) : ell G D x ≤ (G.p D x:ℝ) :=
  (le_add_of_nonneg_left (R_nonneg G D x)).trans
    ((FailWalk.load_bounds hd G x).2.1.trans (FailWalk.Batch.ref_le G D x))

theorem sum_ell (h : G.Critical D) (hd : 20 ≤ D) :
    (∑ x ∈ roots G D, ell G D x) ≤ 12*Fintype.card V :=
  (sum_le_sum (s:=roots G D) fun x _ => ell_le_p hd G x).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
      (sum_deficit h))

theorem ell_slack (M : ℕ) (h : G.Critical D) (hd : 20 ≤ D) (ep : 0 ≤ ε) :
    (∑ x ∈ roots G D, ell G D x * slack G D M ε x) ≤
      (24*ε + 24*M/Real.log D)*Fintype.card V :=
  (sum_le_sum (s:=roots G D) fun x _ => mul_le_mul_of_nonneg_right
    (ell_le_p hd G x) (slack_nn G D M ep x)).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (slack_nn G D M ep x))).trans (sum_slack M h hd ep))

theorem ell_error (M : ℕ) (h : G.Critical D) (hd : 20 ≤ D) (ep : 0 ≤ ε) :
    (∑ x ∈ roots G D, ell G D x * (18*ε + 22*slack G D M ε x + 28/D + 8*M/D)) ≤
      (12*(18*ε + 28/D + 8*M/D) + 22*(24*ε + 24*M/Real.log D))*Fintype.card V := by
  have eq (x : V) : ell G D x * (18*ε + 22*slack G D M ε x + 28/D + 8*M/D) =
      ell G D x * (18*ε + 28/D + 8*M/D) + 22 * (ell G D x * slack G D M ε x) := by ring
  simp_rw [eq]
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_right (sum_ell h hd) (by positivity))
    (mul_le_mul_of_nonneg_left (ell_slack M h hd ep) (by norm_num : (0:ℝ) ≤ 22))).trans_eq ?_
  ring

end
end V6.Asym
