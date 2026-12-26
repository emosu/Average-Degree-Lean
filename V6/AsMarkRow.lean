import V6.AsMarkBase

/-! The pointwise estimate at a marked row and its average over the
neighbors of a low-degree vertex. -/
namespace V6.Asym
open Color Graph Graph.Chain Finset DCount LowSquare Loss Uni Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z : V} {π : V → V → Color V D} {ε δ : ℝ}

theorem mark_compare (h : G.Critical D) (b : Frame G P x y)
    (P₀ : V → ℝ) (hp : ∀ z, P₀ z ≤ 2*T2 G D (FailWalk.loadWeight G D) z) :
    2-2*markAvg P x y (fun z => T2 G D (FailWalk.loadWeight G D) z + (G.p D z:ℝ)) ≤
      markAvg P x y (fun z => Weights.W (G.p D z) - P₀ z) := by
  let A (z) := T2 G D (FailWalk.loadWeight G D) z + (G.p D z:ℝ)
  let k : ℝ := (P.missing x).card
  have kp : 0 < k := by
    unfold k
    rw [Initial.root_size h b]
    positivity
  have step (z : V) : 2 - 2*A z ≤ Weights.W (G.p D z) - P₀ z := by
    unfold A
    linarith only [W_floor (G.p D z),hp z]
  have bound (Q : Space P x y) :
      k*2 - 2*(∑ z ∈ Q.val.marks x y, A z) ≤
        ∑ z ∈ Q.val.marks x y, (Weights.W (G.p D z) - P₀ z) := by
    have q := sum_le_sum (s:=Q.val.marks x y) fun z _ => step z
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,marks_card (sample b Q).B,space_A,← mul_sum] at q
    exact q
  have avg := Post.avg_mono bound
  rw [Post.avg_sub,Post.avg_const,Post.avg_mul] at avg
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right avg kp.le)
  change 2 - 2*(mean (fun Q : Space P x y => ∑ z ∈ Q.val.marks x y, A z) / k) = _
  rw [sub_div,mul_div_cancel_left₀ _ kp.ne',mul_div_assoc]

theorem mark_row (h : G.Critical D) (b : Frame G P x y)
    (P₀ : V → ℝ) (hp : ∀ z, P₀ z ≤ 2*T2 G D (FailWalk.loadWeight G D) z)
    (hb : FailWalk.MarksBound D δ) (dp : 0 ≤ δ) (low : 3*G.deg x < D) :
    Weights.Z₀ (s G D x) - (2*δ + 225/Real.sqrt D) ≤
      2*(3/8)*markAvg P x y (fun z => Weights.W (G.p D z) - P₀ z) -
        (3/8)^2*(Weights.Lstar (s G D x)+1600/Real.sqrt D) := by
  have cmp := mark_compare h b P₀ hp
  have up := hb h b (low_share h low)
  unfold Weights.Z₀ s
  simp only [div_eq_mul_inv] at cmp up ⊢
  linarith only [cmp,up,dp]

theorem mark_neighbor (h : G.Critical D)
    (p : Realizes G (lows G D univ) π)
    (P₀ : V → ℝ) (hp : ∀ z, P₀ z ≤ 2*T2 G D (FailWalk.loadWeight G D) z)
    (hb : FailWalk.MarksBound D δ) (dp : 0 ≤ δ) (hx : x ∈ lows G D univ) :
    max ((D:ℝ)-3*G.deg x) 0 * Weights.Z₀ (s G D x) ≤
      f G D x * g G D x / G.deg x *
        (∑ y ∈ G.N x, (2*(3/8)*markAvg (π x y) x y (fun z => Weights.W (G.p D z) - P₀ z)
          - (3/8)^2*(Weights.Lstar (s G D x)+1600/Real.sqrt D))) +
        (2*(2*δ + 225/Real.sqrt D) + 3/(D:ℝ)) * (G.p D x:ℝ) := by
  have low : 3*G.deg x < D := (mem_filter.mp hx).2
  have dx := degpos h x
  have pg : 0 ≤ f G D x * g G D x / G.deg x :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (g_nonneg h low)) dx.le
  refine (mark_approx (a:=2*δ + 225/Real.sqrt D) h low (by positivity)).trans
    (add_le_add ?_ le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum fun y hy =>
    mark_row h (p x hx y hy) P₀ hp hb dp low) pg)
  rw [sum_const,nsmul_eq_mul,← show G.deg x = (G.N x).card from rfl,← mul_assoc,
    div_mul_cancel₀ _ dx.ne']

end
end V6.Asym