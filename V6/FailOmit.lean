import V6.FailOmitOne
import V6.ForcedMean

/-! The omitted last colors are chosen after the coloring, separately at
each failure. Only the penalty for the exceptional event is extended to
the deterministic set of all neighbors of y. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}

theorem charge_sum (G : Graph V) (P : Color V D) (S : Finset V)
    (F : V → Finset (Fin D)) :
    charge G P S F = ∑ u ∈ S, ∑ i ∈ F u, one G P u i := by
  unfold charge one
  apply sum_congr rfl
  intro u _
  rw [sum_comm (s := F u)]
  apply sum_congr rfl
  intro w _
  rw [sum_comm (s := F u)]
  apply sum_congr rfl
  intro t _
  split
  · next m =>
      obtain ⟨i,hi,ev⟩ := m
      rw [sum_eq_single_of_mem i hi,if_pos ev]
      exact fun j _ ne => if_neg fun ej => ne (P.uniq ej ev)
  · next m =>
      exact (sum_eq_zero fun i hi => if_neg fun ev => m ⟨i,hi,ev⟩).symm

theorem adaptive_point (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (L : V → ℝ) (lp : ∀ t, 0 ≤ L t)
    (lg : ∀ t, (log D)^2 < (G.p D t:ℝ) → (log D)^2-1 ≤ L t)
    (S : Space P x y → Finset V) (F : Space P x y → V → Finset (Fin D)) (B : ℕ)
    (sub : ∀ Q, S Q ⊆ G.N y) (sz : ∀ Q, ∀ u ∈ S Q, (F Q u).card ≤ B)
    (Q : Space P x y) :
    charge G Q.val (S Q) (F Q) ≤
      (B:ℝ)*((D:ℝ)^2/((log D)^2-1)*(∑ u ∈ S Q, DCount.T2 G D L u) +
        ∑ u ∈ G.N y, penalty G P x y Q u) := by
  rw [charge_sum]
  have ex := sum_le_sum_of_subset_of_nonneg (sub Q)
    (fun u _ _ => penalty_nonneg G Q u)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl ex) (Nat.cast_nonneg B))
  rw [mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro u hu
  have pos : 0 ≤ (D:ℝ)^2/((log D)^2-1) * DCount.T2 G D L u + penalty G P x y Q u :=
    (Nat.cast_nonneg _).trans ((big_cap hd L lp lg u).trans
      (le_add_of_nonneg_right (penalty_nonneg G Q u)))
  have per := sum_le_card_nsmul (F Q u) (one G Q.val u) _
    (fun i _ => one_adaptive h f hd L lp lg Q u i)
  rw [nsmul_eq_mul] at per
  exact per.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sz Q u hu)) pos)

theorem adaptive_mean (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (L : V → ℝ) (lp : ∀ t, 0 ≤ L t)
    (lg : ∀ t, (log D)^2 < (G.p D t:ℝ) → (log D)^2-1 ≤ L t)
    (S : Space P x y → Finset V) (F : Space P x y → V → Finset (Fin D)) (B : ℕ)
    (sub : ∀ Q, S Q ⊆ G.N y) (sz : ∀ Q, ∀ u ∈ S Q, (F Q u).card ≤ B) :
    mean (fun Q => charge G Q.val (S Q) (F Q)) ≤
      (B:ℝ)*((D:ℝ)^2/((log D)^2-1)*mean (fun Q => ∑ u ∈ S Q, DCount.T2 G D L u) +
        (D:ℝ)*(D*(D:ℝ)^(2/3:ℝ) + D*(log D)^2 + (D:ℝ)^2*(768^24/(D:ℝ)^6))) := by
  have pl : mean (fun Q : Space P x y => ∑ u ∈ G.N y, penalty G P x y Q u) ≤
      (D:ℝ)*(D*(D:ℝ)^(2/3:ℝ) + D*(log D)^2 + (D:ℝ)^2*(768^24/(D:ℝ)^6)) := by
    rw [mean_finsum _ (fun Q => penalty G P x y Q)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap y)) (by positivity))
    rw [Graph.deg,← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun u _ => penalty_mean h P x y u hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl pl) (Nat.cast_nonneg B))
  unfold mean
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) fun Q _ => adaptive_point h f hd L lp lg S F B sub sz Q)
      (Nat.cast_nonneg _)) ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,mul_div_assoc,add_div,mul_div_assoc]

theorem adaptive_normalized (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (L : V → ℝ) (lp : ∀ t, 0 ≤ L t)
    (lg : ∀ t, (log D)^2 < (G.p D t:ℝ) → (log D)^2-1 ≤ L t)
    (S : Space P x y → Finset V) (F : Space P x y → V → Finset (Fin D)) (B : ℕ)
    (sub : ∀ Q, S Q ⊆ G.N y) (sz : ∀ Q, ∀ u ∈ S Q, (F Q u).card ≤ B) :
    mean (fun Q => charge G Q.val (S Q) (F Q)) / (D:ℝ)^3 ≤
      (B:ℝ)*((mean (fun Q => ∑ u ∈ S Q, DCount.T2 G D L u) / D)/((log D)^2-1)
        + ((D:ℝ)^(2/3:ℝ)+(log D)^2)/D + 768^24/(D:ℝ)^6) := by
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have lgp := sub_pos.mpr (log_sq_one hd)
  refine (div_le_div_of_nonneg_right (adaptive_mean h f hd L lp lg S F B sub sz)
    (pow_nonneg dp.le 3)).trans_eq ?_
  field_simp
  ring

end
end V6.FailOmit
