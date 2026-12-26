import V6.UniYSource

/-! Energy lower bound for the intermediate vertices in Theorem 1. -/
namespace V6.Uni.YProof
open Color Graph Graph.Chain Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z v : V}

theorem source (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D) (U : Finset V) (x : V) :
    ∃ (n : ℕ) (C : Finset V), C ⊆ G.N x ∧
      (x ∈ U → Uniform.bm (G.p D x) (s G D x) + Uniform.ell D (G.p D x) *
        av G x (fun y => Uniform.Pw D (G.p D x) n (s G D x) (q r x y)) ≤
        ∑ v, (short G D U x v + long G D U C x v)) := by
  by_cases hx : x ∈ U
  case neg => exact ⟨0,∅,empty_subset _,fun h => (hx h).elim⟩
  have a := short_bound h hd hx
  by_cases root : 12 ≤ G.p D x
  · obtain ⟨n,C,sub,mx⟩ := attain h hd r hx root
    refine ⟨n,C,sub,fun _ => ?_⟩
    rw [sum_add_distrib,long_eq hx sub]
    exact add_le_add a (mul_le_mul_of_nonneg_left mx (Initial.ell_bounds hd _).1)
  have e : Uniform.ell D (G.p D x) = 0 := by
    have u := (Initial.ell_bounds hd (G.p D x)).2.2
    rw [Nat.sub_eq_zero_of_le (show G.p D x ≤ 11 by omega),Nat.cast_zero] at u
    exact le_antisymm u (Initial.ell_bounds hd _).1
  refine ⟨0,∅,empty_subset _,fun _ => ?_⟩
  rw [sum_add_distrib,long_eq hx (empty_subset (G.N x)),e,zero_mul,zero_mul,add_zero,add_zero]
  exact a

end
end V6.Uni.YProof

namespace V6.Uni
open YProof Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V}

theorem y_bound (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D) (U : Finset V) :
    ∃ (n : V → ℕ) (M : V → ℝ), (∑ x ∈ U, gainY r n x) ≤ energy (Y G U) M := by
  choose n C spec using source h hd r U
  refine ⟨n,flow G D U C,?_⟩
  have w := sum_le_sum (s:=U) fun x hx => (spec x).2 hx
  rw [sum_comm] at w
  exact w.trans (sum_le_sum fun v _ => point hd C (fun x _ => (spec x).1) v)

end
end V6.Uni
