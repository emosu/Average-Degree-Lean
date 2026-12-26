import V6.AsAuxCompare
import V6.AsAux

/-! Apply the auxiliary estimate to the actual data at every relevant
neighbor. The residual palette has at least one color. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type} [Fintype V] {G : Graph V} {D : ℕ} {x y z : V}
    {P : Color V D} {e : Fin D} {I : Finset (Fin D)} {ε : ℝ}

variable {M : ℕ}

theorem aux_ready (r : Conditions D M ε) (h : G.Critical D) (c : ∀ x, Choice G D x ε) :
    (∑ x, R G D x * Weights.G (c x).q) ≤
      2*(∑ x, Weights.W (G.p D x)*Q G D x) - (11/40)^2*(∑ x, (T G D (R G D) x)^2) +
        Uni.energy (D' G D) (fun y => 6/25*N G D c y) +
        (50*ε + 20*FailWalk.priceError D 13 + 1000/D)*Fintype.card V +
        4*(∑ x, R G D x * slack G D M ε x) := by
  have hd := r.hd
  obtain ⟨a⟩ := Uni.data_exists h (by omega)
  refine aux h (by omega) r.ep.le c (slack G D M ε) (slack_nn G D M r.ep.le) ?_ ?_
  · intro x _ hi
    have cap := hi.trans r.hm
    rw [slack,if_pos cap]
    refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) r.ep.le) ?_
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
    exact fun y m => mem_filter.mpr ⟨(mem_filter.mp m).1,
      fun p => (mem_filter.mp m).2 p.2⟩
  intro x low high y hy good
  let P := a.π x y
  have f : Frame G P x y := a.frame x y hy
  have sz : (P.missing x).card = G.p D x + 1 := start_card h f
  obtain ⟨I,sub,ci⟩ := exists_subset_card_eq
    (Nat.sub_le (P.missing x).card 3)
  have rem : (P.missing x \ I).card = 3 := by have := card_sdiff_add_card_eq_card sub; omega
  have he : P.miss y (a.η x y) := a.miss x y hy
  have lg : ((0:ℕ):ℝ) ≤ Real.log D := by
    rw [Nat.cast_zero]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  exact ⟨P,a.η x y,I,0,f,he,sub,by omega,
    fixed_compare r h f he (c x) (high.trans r.hm) good sub rem lg⟩

end
end V6.Asym
