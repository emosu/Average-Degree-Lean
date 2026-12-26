import V6.UniRate
namespace V6.Uni
open Color Graph Graph.Chain Finset DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {U : Finset V} {x y z t w : V}

theorem strict_average (h : G.Critical D) (x : V) (B b L T : ℝ) (P Q : V → ℝ)
    (lt : ∀ y ∈ G.N x, B < b + L*(P y + Q y) + T) :
    B < (b + L * av G x P) + L * av G x Q + T := by
  have ne := card_pos.mp (h.deg_pos x)
  have dp : (0:ℝ) < G.deg x := by exact_mod_cast h.deg_pos x
  have a := sum_lt_sum_of_nonempty ne lt
  simp only [sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul] at a
  change (G.deg x:ℝ)*B < (G.deg x:ℝ)*b + L*((∑ y ∈ G.N x, P y)+(∑ y ∈ G.N x,Q y)) +
    (G.deg x:ℝ)*T at a
  refine lt_of_mul_lt_mul_left (a.trans_eq ?_) dp.le
  unfold av
  field_simp
  ring

theorem gain (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D) (n : V → ℕ) (x : V) :
    Uniform.Bu (G.p D x) < gainY r n x + gainW r x + bonus G D x := by
  have dp : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  let m := G.p D x
  let u := s G D x
  apply strict_average h x (Uniform.Bu m) (Uniform.bm m u) (Uniform.ell D m) (bonus G D x)
    (fun y => Uniform.Pw D m (n x) u (q r x y))
    (fun y => Uniform.Q m u (1/(m:ℝ)) (q r x y) (Uniform.cap u) (Uniform.T₂ (m-1)))
  intro y hy
  obtain ⟨l,b⟩ := q_range h hd r hy
  have a := ((h.lemma_4_4 hd).2 x).2.2 (n x) (q r x y) l b
  simpa only [m,u,bonus,s,mul_div_cancel₀ _ dp.ne'] using a

theorem sum_gain (h : G.Critical D) (hd : 36 ≤ D) (r : Data G D)
    (n : V → ℕ) (hu : U.Nonempty) :
    (∑ x ∈ U, Uniform.Bu (G.p D x)) <
      (∑ x ∈ U, gainY r n x) + (∑ x ∈ U, gainW r x) + ∑ x ∈ U, bonus G D x := by
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_lt_sum_of_nonempty hu fun x _ => gain h hd r n x

theorem energy_cap (A C : V → ℝ) : energy A C ≤ ∑ z, (A z)^2 := by
  apply sum_le_sum
  intro z _
  dsimp
  linarith only [sq_nonneg (A z - C z)]

theorem energy_add (A C K : V → ℝ) :
    energy A C + energy (fun z => A z - C z) K = energy A (fun z => C z + K z) := by
  unfold energy
  rw [← sum_add_distrib]
  exact sum_congr rfl fun z _ => by ring


end
end V6.Uni
