import V6.UniCompare
import V6.UniSum
import V6.UniY
import V6.UniW
import V6.UniK

/-! Theorem 1, including its assertion for every nonempty U. -/
namespace V6.Uni
open Color Graph Graph.Chain Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z t w : V}

theorem large_uniform (h : G.Critical D) (hd : 36 ≤ D) : G.LocalBound D := by
  intro U hu
  obtain ⟨r⟩ := data_exists h hd
  obtain ⟨n,M,ym⟩ := y_bound h hd r U
  obtain ⟨A,wa,cap⟩ := w_bound h hd r U
  obtain ⟨K,wk⟩ := k_bound h hd r U A cap
  apply of_square h hd
  have w : (∑ x ∈ U, gainW r x) + (∑ x ∈ U, bonus G D x) ≤ ∑ z, (W G D U z)^2 := by
    apply le_trans (add_le_add wa wk)
    rw [energy_add]
    exact energy_cap _ _
  have c := sum_gain h hd r n hu
  rw [add_assoc] at c
  exact c.trans_le (add_le_add (ym.trans (energy_cap _ _)) w)

end
end V6.Uni

namespace V6.Graph
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : Graph V} {D : ℕ}

theorem Critical.theorem_1 (h : G.Critical D) :
    G.LocalBound D ∧ (D : ℝ) - 23/2 < G.avg := by
  by_cases r : D ≤ 35
  · exact h.established_range r
  have a := Uni.large_uniform h (by omega)
  refine ⟨a,?_⟩
  obtain ⟨v,_⟩ := h.attained
  have hu : G.ball2 univ = univ := by simp [ball2,ball1]
  have w := a univ ⟨v,mem_univ _⟩
  rw [hu,card_univ] at w
  rw [h.average_iff]
  have c : (2:ℝ) * ((∑ x, G.p D x : ℕ):ℝ) < 23 * (Fintype.card V:ℝ) := by exact_mod_cast w
  linarith

theorem uniform_target : UniformTarget := fun _ _ _ _ h => h.theorem_1.1
end V6.Graph
