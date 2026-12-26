import V6.AsUpperShift

/-! Cancel the two square norms against the vertex comparison. -/
namespace V6.Asym
open Graph Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {G : Graph V} {D M : ℕ} {x : V}

variable {q P Y : V → ℝ} {ε : ℝ}

theorem score_compare (h : G.Critical D) (hd : 20 ≤ D) (hM : 12 ≤ M) (hc : 3*M ≤ 2*D)
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ (G.deg x:ℝ)/D) :
    (∑ x, (G.p D x:ℝ)) + (∑ x, Weights.W (G.p D x)^2) +
      (∑ x, Weights.Dc (G.p D x)^2) ≤
      Weights.C*Fintype.card V + ∑ x, score G D M q x := by
  have le := sum_le_sum (s:=univ) fun x _ =>
    ((h.lemma_6_6 hd M hM hc).2 x).2 (q x) (hq x).1 (hq x).2
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,mul_comm _ Weights.C] at le
  exact le

theorem cancel_estimate (h : G.Critical D) (hd : 20 ≤ D) (hM : 12 ≤ M) (hc : 3*M ≤ 2*D)
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ (G.deg x:ℝ)/D)
    (lower : (∑ x, score G D M q x) ≤ front G D P Y + ε*Fintype.card V) :
    (∑ x, (G.p D x:ℝ)) ≤ (Weights.C+6/(D:ℝ)+ε)*Fintype.card V := by
  have comp := score_compare h hd hM hc hq
  have upper := front_upper h P Y
  linarith only [comp,lower,upper]

theorem cancel (h : G.Critical D) (hd : 20000 ≤ D) (hM : 12 ≤ M) (hc : 3*M ≤ 2*D)
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ (G.deg x:ℝ)/D) (he : ε ≤ 1/1000)
    (lower : (∑ x, score G D M q x) ≤ front G D P Y + ε*Fintype.card V) :
    (D:ℝ)-5 < G.avg := by
  obtain ⟨v,_⟩ := h.attained
  haveI : Nonempty V := ⟨v⟩
  have pos : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have d : (20000:ℝ) ≤ D := by exact_mod_cast hd
  have a : 6/(D:ℝ) ≤ 3/10000 :=
    (div_le_iff₀ (by linarith : (0:ℝ) < D)).mpr (by linarith)
  have small : Weights.C + 6/(D:ℝ) + ε < 5 := by
    unfold Weights.C
    linarith only [a,he]
  rw [h.average_iff,Nat.cast_sum]
  exact (cancel_estimate h (by omega) hM hc hq lower).trans_lt
    (mul_lt_mul_of_pos_right small pos)

end
end V6.Asym
