import V6.AsMarkRow

/-! Section 6, contribution from marks. The error term is uniform over
the graph, the realizable colorings and the function P₀. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset DCount LowSquare Loss Uni Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z : V} {π : V → V → Color V D} {ε δ : ℝ}

theorem mark_finite (h : G.Critical D) (hd : 34 ≤ D)
    (p : Realizes G (lows G D univ) π)
    (P₀ : V → ℝ) (hp : ∀ z, P₀ z ≤ 2*T2 G D (FailWalk.loadWeight G D) z)
    (hb : FailWalk.MarksBound D δ) (dp : 0 ≤ δ) :
    (∑ x, max ((D:ℝ)-3*G.deg x) 0 * Weights.Z₀ ((G.deg x:ℝ)/D)) ≤
      energy (fun z => Weights.W (G.p D z) - P₀ z) (K₀ G (lows G D univ) π (3/8)) +
        (2*(2*δ+225/Real.sqrt D)+3/(D:ℝ)) * (12*Fintype.card V) := by
  have small : ∀ t ∈ lows G D univ, 3*G.deg t < D := fun _ ht => (mem_filter.mp ht).2
  have sq := (LCount.lemma_3_5 h hd small p (3/8)).2
  have bound := markcommon_row h p (fun z => Weights.W (G.p D z) - P₀ z) (3/8)
    (fun x => Weights.Lstar (s G D x)+1600/Real.sqrt D) sq
  have rows := sum_le_sum (s:=lows G D univ)
    (fun _ hx => mark_neighbor h p P₀ hp hb dp hx)
  rw [sum_add_distrib,← mul_sum] at rows
  have cost : (∑ x ∈ lows G D univ, (G.p D x:ℝ)) ≤ 12*Fintype.card V :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans
      (sum_deficit h)
  refine le_trans (le_of_eq ?_) (rows.trans (add_le_add bound
    (mul_le_mul_of_nonneg_left cost (by positivity))))
  symm
  apply sum_subset (subset_univ _)
  intro x hx n
  have m : D ≤ 3 * G.deg x := le_of_not_gt (fun t => n (mem_filter.mpr ⟨hx,t⟩))
  have v : (D:ℝ) ≤ 3*G.deg x := by exact_mod_cast m
  rw [max_eq_right (sub_nonpos.mpr v),zero_mul]

private theorem mark_small (ep : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, (2*(2*(ε/96)+225/Real.sqrt D)+3/(D:ℝ))*12 ≤ ε := by
  have nat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have root : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [nat.eventually_ge_atTop (b^2)] with n h
    exact (le_abs_self b).trans ((Real.sqrt_sq_eq_abs b).symm.le.trans (Real.sqrt_le_sqrt h))
  filter_upwards [nat.eventually_ge_atTop (144/ε),
    root.eventually_ge_atTop (21600/ε)] with D dn rn
  have d : (0:ℝ) < D := lt_of_lt_of_le (by positivity) dn
  have r : 0 < Real.sqrt D := by positivity
  have u : 3/(D:ℝ) ≤ ε/48 := by
    rw [div_le_iff₀ d]
    linarith only [(div_le_iff₀ ep).mp dn]
  have v : 225/Real.sqrt D ≤ ε/96 := by
    rw [div_le_iff₀ r]
    linarith only [(div_le_iff₀ ep).mp rn]
  linarith only [u,v]

/-- The full marked contribution of equation (as:markend). -/
theorem mark_end (ep : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ {V : Type} [Fintype V] {G : Graph V} {π : V → V → Color V D},
    G.Critical D → Realizes G (lows G D univ) π →
      ∀ P₀ : V → ℝ, (∀ z, P₀ z ≤ 2*T2 G D (FailWalk.loadWeight G D) z) →
      (∑ x, max ((D:ℝ)-3*G.deg x) 0 * Weights.Z₀ ((G.deg x:ℝ)/D)) ≤
        energy (fun z => Weights.W (G.p D z) - P₀ z) (K₀ G (lows G D univ) π (3/8)) +
        ε*Fintype.card V := by
  have dp : 0 < ε/96 := by positivity
  filter_upwards [eventually_ge_atTop 34,FailWalk.lemma_6_5 dp,mark_small ep] with D hd hb small
  intro V inst G π h p P₀ hp
  refine (mark_finite h hd p P₀ hp hb dp.le).trans (add_le_add le_rfl ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)

end
end V6.Asym