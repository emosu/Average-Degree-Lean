import V6.AsAllRows
import V6.AsPrimaryTotal
import V6.AsAuxSmall
import V6.AsUpper
import V6.UniCompare

/-! The second global comparison. All thresholds are chosen before the graph.
The same set at each vertex enters the two squares. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset Loss Joint FailWalk DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n k N M : ℕ} {P : Color V D} {G : Graph V}
    {x y t : V} {e : Fin D} {A I : Finset (Fin D)} {ε : ℝ}


theorem score_sum (h : G.Critical D) (M : ℕ) (c : ∀ x, Choice G D x ε) :
    (∑ x, score G D M (fun t => (c t).q) x) =
      (∑ x, R G D x * Weights.G (c x).q) +
      (∑ x ∈ roots G D, ell G D x * Weights.gain M (G.p D x) ((G.deg x:ℝ)/D) (c x).q) +
      ∑ x, max ((D:ℝ)-3*G.deg x) 0 * Weights.Z₀ ((G.deg x:ℝ)/D) := by
  let g (x : V) := ell G D x * Weights.gain M (G.p D x) ((G.deg x:ℝ)/D) (c x).q
  have su : ∑ x ∈ roots G D, g x = ∑ x, g x := by
    refine sum_subset (subset_univ _) ?_
    intro x _ nx
    simp [g,ell,Weights.ell,show ¬ 13 ≤ G.p D x from mt mem_roots.mpr nx]
  rw [su,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr ((h.deg_pos x).trans_le (h.cap x))
  simp only [score,Weights.S,g,R,ell,mul_div_cancel₀ _ dp.ne']

theorem two_squares (r : Conditions D M ε) (h : G.Critical D)
    (c : ∀ x, Choice G D x ε) :
    ∃ P Y : V → ℝ, (∑ x, score G D M (fun t => (c t).q) x) ≤
      front G D P Y + (3101*ε)*Fintype.card V := by
  obtain ⟨F,τ,rows,out⟩ := all_rows r h c
  obtain ⟨P,Y,p,main⟩ := root_total r h c rows out
  obtain ⟨π,fr⟩ := LowSquare.realize h (Uni.lows G D univ)
  let K := LowSquare.K₀ G (Uni.lows G D univ) π (3/8)
  have mark := r.mark h fr P p
  have aux' := aux_small r h c
  have fee := mul_le_mul_of_nonneg_right (roots_error r)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  refine ⟨fun t => P t + K t,Y,?_⟩
  rw [score_sum h M c,front,← Uni.energy_add]
  unfold front at main
  unfold K
  linarith only [main,aux',mark,fee]

theorem large_degree (r : Conditions D M ε) (he : 3101*ε ≤ 1/1000)
    (h : G.Critical D) : (D:ℝ)-5 < G.avg := by
  let c (x : V) := Classical.choice (select_set G D x r.ep.le)
  obtain ⟨P,Y,lower⟩ := two_squares r h c
  exact cancel h r.hd r.hm (by have := r.lim; omega) (q:=fun x => (c x).q)
    (fun x => (c x).bounds) he lower

end
end V6.Asym

namespace V6.Graph
open Filter

theorem theorem_2 : ∃ D₀ : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V) (D : ℕ),
    D₀ ≤ D → G.Critical D → (D : ℝ) - 5 < G.avg := by
  obtain ⟨M,H⟩ := Asym.thresholds (by norm_num : (0:ℝ) < 1/10000000) (by norm_num)
  obtain ⟨D₀,k⟩ := eventually_atTop.1 H
  exact ⟨D₀,fun _ _ _ D hd h => Asym.large_degree (k D hd) (by norm_num) h⟩

theorem large_target : LargeTarget := theorem_2
end V6.Graph