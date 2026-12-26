import V6.DSpend
import V6.DShortYNumeric

/-! Summing the costs on and off the destination set at the same
coloring, then dividing by the cardinality of the coloring space. -/
namespace V6.DCount
open Color Graph Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y : V} {b : V → ℝ}

def T2 (G : Graph V) (D : ℕ) (b : V → ℝ) (x : V) :=
  (∑ v ∈ G.N x, ∑ t ∈ G.N v, b t)/(D:ℝ)^2

private theorem complement_bound {W : Finset V} {B : ℝ}
    (sub : W ⊆ G.N x) (atY : (∑ t ∈ G.N y, b t) ≤ B)
    (maxi : ∀ v ∈ G.N x, (∑ t ∈ G.N v, b t) ≤ ∑ t ∈ G.N y, b t) :
    through G b (G.N x) ≤ through G b W + ((G.deg x : ℝ)-W.card)*B := by
  have outside := sum_le_sum (s := G.N x \ W)
    fun v hv => (maxi v (mem_sdiff.mp hv).1).trans atY
  rw [sum_const,nsmul_eq_mul,Nat.eq_sub_of_add_eq (card_sdiff_add_card_eq_card sub),Nat.cast_sub (card_le_card sub)] at outside
  unfold through
  rw [← sum_sdiff sub,add_comm]
  exact add_le_add le_rfl outside

theorem short_avg {W : Space P x y → Finset V} {R : Space P x y → Finset (Fin D)}
    {k o : ℕ} (hk : 4 ≤ k) (ks : k + G.deg x = D+1) (os : o = G.deg x - 2)
    (m2 : 2 ≤ G.deg x) (hD : 36 ≤ D)
    (sub : ∀ Q, W Q ⊆ G.N x) (rs : ∀ Q, (R Q).card ≤ o)
    (atY : ∀ Q, (∑ t ∈ G.N y, b t) ≤ 9*((W Q).card:ℝ) + (R Q).card)
    (maxi : ∀ v ∈ G.N x, (∑ t ∈ G.N v, b t) ≤ ∑ t ∈ G.N y, b t)
    (bx : b x ≤ min ((k:ℝ)-3) 9)
    (bound : (∑ Q, through G b (W Q)) ≤ ∑ Q, ((W Q).card * (2 + b x + 9 + 6/(k:ℝ)) +
      (o:ℝ)*(k+↑(if k=4 then 4 else 2 : ℕ)) +
      (((o:ℝ)-(R Q).card)*((o:ℝ)-1+EP.tau k*(W Q).card) +
       ((R Q).card:ℝ)*(2*((o:ℝ)-1)/k+(1-1/(k:ℝ))*(W Q).card)))) :
    T2 G D b x ≤ ShortCost.E D (↑(D-G.deg x:ℕ)) := by
  let off (Q : Space P x y) :=
    ((G.deg x:ℝ)-(W Q).card)*(9*((W Q).card:ℝ)+(R Q).card)
  have d : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  have n : (0:ℝ) < Fintype.card (Space P x y) := Nat.cast_pos.mpr Fintype.card_pos
  have start : (∑ _Q : Space P x y, through G b (G.N x)) ≤
      (∑ Q, through G b (W Q)) + ∑ Q, off Q := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun Q _ => complement_bound (sub Q) (atY Q) maxi
  have full : (∑ _Q : Space P x y, through G b (G.N x)) ≤
      ∑ _Q : Space P x y, (D:ℝ)^2 * ShortCost.E D (↑(D-G.deg x:ℕ)) := by
    refine (start.trans (add_le_add bound le_rfl)).trans ?_
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro Q _
    refine le_trans ?_ (short_numeric (l := (W Q).card) hD m2 hk ks os (rs Q))
    unfold off
    linarith only [mul_le_mul_of_nonneg_left bx (Nat.cast_nonneg (α := ℝ) (W Q).card)]
  simp only [sum_const,card_univ,nsmul_eq_mul] at full
  rw [T2,div_le_iff₀' (pow_pos d 2)]
  exact le_of_mul_le_mul_left full n

end
end V6.DCount
