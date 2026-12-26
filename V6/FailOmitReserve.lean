import V6.FailOmitReservePoint

/-! Expected cost of omitting a fixed palette of reserved row colors.
No independence is assumed for the set of failures. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}
variable {r K : ℝ} {L : V → ℝ} {S : Space P x y → Finset V}

def reserveRate (K r : ℝ) (D : ℕ) : ℝ :=
  (K+1)/r + (2*r*(r^2+4) + D*r^2*(768^24/(D:ℝ)^6))/D

theorem reserved_mean (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ G.p D t)
    (hr : 0 < r) (small : 2*r*((D:ℝ)^(2/3:ℝ)+2) ≤ D)
    (sub : ∀ Q, S Q ⊆ G.N y)
    (avg : mean (fun Q => ∑ u ∈ S Q, DCount.T2 G D L u) / D ≤ K) (i : Fin D) :
    mean (fun Q => reserved G Q.val L (S Q) i) / (D:ℝ)^3 ≤ reserveRate K r D := by
  let E := listed G D y L r
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hp : (0:ℝ) < Fintype.card (Space P x y) := by exact_mod_cast Fintype.card_pos
  have sz := listed_size h hd lp hr y
  have use : mean (fun Q : Space P x y => selected Q.val E i) ≤
      2*r*(r^2+4) + D*r^2*(768^24/(D:ℝ)^6) := by
    have heavy (p) (m : p ∈ E) := (mem_filter.mp m).2.2
    refine (selected_mean f hd lp cap hr small heavy i).trans (add_le_add ?_
      (mul_le_mul_of_nonneg_right sz (by positivity)))
    refine (mul_le_mul_of_nonneg_left (add_le_add sz le_rfl) (by positivity : 0 ≤ 2*r/D)).trans_eq ?_
    field_simp
    ring
  have step : mean (fun Q => reserved G Q.val L (S Q) i) ≤
      (D:ℝ)^2/r*(mean (fun Q => ∑ u ∈ S Q, DCount.T2 G D L u) + D) +
      (D:ℝ)^2*mean (fun Q : Space P x y => selected Q.val E i) := by
    unfold mean
    refine le_trans (div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun Q _ =>
      reserved_point h hd lp cap hr Q.val (sub Q) i) hp.le) ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,card_univ,
      nsmul_eq_mul,add_div,mul_div_assoc,mul_div_assoc ((D:ℝ)^2),add_div,mul_div_cancel_left₀ _ hp.ne']
  have bound := step.trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add ((div_le_iff₀ dp).mp avg) le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left use (sq_nonneg _)))
  refine (div_le_div_of_nonneg_right bound (pow_nonneg dp.le 3)).trans_eq ?_
  unfold reserveRate
  field_simp
  ring

def reservedSet (G : Graph V) (P : Color V D) (L : V → ℝ) (S : Finset V)
    (R : Finset (Fin D)) :=
  ∑ u ∈ S, ∑ w ∈ G.N u, if ∃ i ∈ R, P.edge u w i then ∑ t ∈ G.N w, L t else 0

theorem reservedSet_eq (G : Graph V) (P : Color V D) (L : V → ℝ)
    (A : Finset V) (R : Finset (Fin D)) :
    reservedSet G P L A R = ∑ i ∈ R, reserved G P L A i := by
  unfold reservedSet reserved
  rw [sum_comm (s := R)]
  apply sum_congr rfl
  intro u _
  rw [sum_comm (s := R)]
  apply sum_congr rfl
  intro w _
  split
  · next m =>
      obtain ⟨i,hi,ev⟩ := m
      rw [sum_eq_single_of_mem i hi,if_pos ev]
      exact fun j _ ne => if_neg fun ej => ne (P.uniq ej ev)
  · next m =>
      exact (sum_eq_zero fun i hi => if_neg fun ev => m ⟨i,hi,ev⟩).symm

theorem reservedSet_mean (h : G.Critical D) (f : Frame G P x y) (hd : 64 ≤ D)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ G.p D t)
    (hr : 0 < r) (small : 2*r*((D:ℝ)^(2/3:ℝ)+2) ≤ D)
    (sub : ∀ Q, S Q ⊆ G.N y)
    (avg : mean (fun Q => ∑ u ∈ S Q, DCount.T2 G D L u) / D ≤ K) (R : Finset (Fin D)) :
    mean (fun Q => reservedSet G Q.val L (S Q) R) / (D:ℝ)^3 ≤
      (R.card:ℝ) * reserveRate K r D := by
  simp_rw [reservedSet_eq]
  rw [mean_finsum R (fun Q i => reserved G Q.val L (S Q) i),sum_div,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i _ => reserved_mean h f hd lp cap hr small sub avg i

end
end V6.FailOmit
