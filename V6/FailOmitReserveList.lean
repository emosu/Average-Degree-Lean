import V6.FailOmitReserveBase

/-! A deterministic list contains every heavy row from a vertex of
bounded two-step weight. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}
variable {r K : ℝ} {L : V → ℝ} {S : Space P x y → Finset V}

theorem TL_pos (G : Graph V) (D : ℕ) (lp : ∀ t, 0 ≤ L t) (w : V) :
    0 ≤ TL G D L w := div_nonneg (sum_nonneg fun t _ => lp t) (Nat.cast_nonneg _)

theorem T2_pos (G : Graph V) (D : ℕ) (lp : ∀ t, 0 ≤ L t) (u : V) :
    0 ≤ DCount.T2 G D L u :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun t _ => lp t) (sq_nonneg _)

theorem row_cap (h : G.Critical D) (cap : ∀ t, L t ≤ G.p D t) (w : V) :
    (∑ t ∈ G.N w, L t) ≤ (D:ℝ)^2 := by
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap w)) (Nat.cast_nonneg _))
  rw [Graph.deg,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun t _ => (cap t).trans
    (Nat.cast_le.mpr (by unfold Graph.p; omega))

theorem listed_size (h : G.Critical D) (hd : 64 ≤ D)
    (lp : ∀ t, 0 ≤ L t) (hr : 0 < r) (y : V) :
    ((listed G D y L r).card:ℝ) ≤ (D:ℝ)*r^2 := by
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have row (u : V) : (∑ w ∈ G.N u, if DCount.T2 G D L u ≤ r ∧ (D:ℝ)/r ≤ TL G D L w
      then (D:ℝ)/r else 0) ≤ D*r := by
    by_cases le : DCount.T2 G D L u ≤ r
    · refine le_trans (b := ∑ w ∈ G.N u, TL G D L w) ?_ ?_
      · apply sum_le_sum
        intro w _
        split
        · next q => exact q.2
        · exact TL_pos G D lp w
      · unfold TL
        rw [← sum_div]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left le dp.le)
        unfold DCount.T2
        exact le_of_eq (by field_simp; ring)
    · simp [le,mul_nonneg dp.le hr.le]
  apply le_of_mul_le_mul_right _ (div_pos dp hr)
  rw [← nsmul_eq_mul,← sum_const,listed,sum_filter,
    walks_sum G y (fun u w => if DCount.T2 G D L u ≤ r ∧ (D:ℝ)/r ≤ TL G D L w
      then (D:ℝ)/r else 0)]
  have s := sum_le_card_nsmul (G.N y) _ _ (fun u _ => row u)
  rw [nsmul_eq_mul] at s
  refine s.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap y))
    (mul_nonneg dp.le hr.le)).trans_eq ?_)
  field_simp
  ring

end
end V6.FailOmit
