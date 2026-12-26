import V6.AsBlankPrice
import V6.AsMark
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint FailWalk DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n k N M : ℕ} {P : Color V D} {G : Graph V}
    {x y t : V} {e : Fin D} {A I : Finset (Fin D)} {ε : ℝ}
open FailWalk.Batch
variable {b : Bool} {r : ℝ}

open Filter
open scoped Topology

structure Conditions (D M : ℕ) (ε : ℝ) : Prop where
  hd : 20000 ≤ D
  hm : 12 ≤ M
  lim : 6*M ≤ D
  high : (M:ℝ) ≤ Real.sqrt (Real.log D)
  ep : 0 < ε
  eu : ε ≤ 1
  small : (M+1:ℕ)/(D:ℝ) ≤ ε
  dirty : (M:ℝ)/Real.log D ≤ ε
  fixed : ∀ k ≤ M+1, FixedBound D k ε
  prices : ∀ k ≤ M+1, priceError D k ≤ ε
  large : ∀ k, M ≤ k → Large.Sound D k ε
  joint : ∃ D₀ m₀, D₀ ≤ D ∧ m₀ ≤ M ∧ JointUniform 24 ε D₀ m₀
  mark : ∀ {V : Type} [Fintype V] {G : Graph V} {π : V → V → Color V D},
    G.Critical D → LowSquare.Realizes G (Uni.lows G D univ) π →
    ∀ P0 : V → ℝ, (∀ z, P0 z ≤ 2*T2 G D (FailWalk.loadWeight G D) z) →
    (∑ x, max ((D:ℝ)-3*G.deg x) 0 * Weights.Z₀ ((G.deg x:ℝ)/D)) ≤
      Uni.energy (fun z => Weights.W (G.p D z) - P0 z)
        (LowSquare.K₀ G (Uni.lows G D univ) π (3/8)) + ε*Fintype.card V

theorem thresholds (ep : 0 < ε) (eu : ε ≤ 1) : ∃ M : ℕ, ∀ᶠ D : ℕ in atTop,
    Conditions D M ε := by
  obtain ⟨D₀,m₀,u,_⟩ := lemma_6_3 (by norm_num : (0:ℝ) ≤ 24) ep
  obtain ⟨N,H⟩ := Large.eventual_walk ep
  let M := max 12 (max N m₀)
  have fixed : ∀ᶠ D : ℕ in atTop, ∀ k ≤ M+1, FixedBound D k ε ∧ priceError D k ≤ ε := by
    have a : ∀ᶠ D : ℕ in atTop, ∀ k ∈ range (M+2), FixedBound D k ε ∧ priceError D k ≤ ε := by
      rw [eventually_all_finset]
      intro k _
      exact (fixed_eventually k ep).and ((price_zero k).eventually (ge_mem_nhds ep))
    filter_upwards [a] with D a k hk
    exact a k (mem_range.mpr (by omega))
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hn
  have sm : Tendsto (fun D : ℕ => ((M+1:ℕ):ℝ)/D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have sl : Tendsto (fun D : ℕ => (M:ℝ)/Real.log D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  refine ⟨M,?_⟩
  filter_upwards [eventually_ge_atTop (20000+6*M+D₀+N),fixed,
    hl.eventually_ge_atTop ((M:ℝ)^2),sm.eventually (ge_mem_nhds ep),
    sl.eventually (ge_mem_nhds ep),mark_end ep] with D d f lg s r t
  have high := (Real.sqrt_sq (Nat.cast_nonneg M)).symm.trans_le (Real.sqrt_le_sqrt lg)
  have b : 12 ≤ M ∧ N ≤ M ∧ m₀ ≤ M := by unfold M; omega
  refine ⟨by omega,b.1,by omega,high,ep,eu,s,r,fun k hk => (f k hk).1,
    fun k hk => (f k hk).2,fun k hk => H D k (by omega) (by omega),
    ⟨D₀,m₀,by omega,b.2.2,u⟩,?_⟩
  exact fun h p => t h p

end
end V6.Asym