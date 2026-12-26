import V6.FailOmitReserveMean
import V6.FailOmitReserveList

/-! The unlisted rows are either light or originate above the cutoff
for the two-step weight. A reserved color uses at most one row per source. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}
variable {r K : ℝ} {L : V → ℝ} {S : Space P x y → Finset V}

def ticket (G : Graph V) (P : Color V D) (L : V → ℝ) (r : ℝ) (i : Fin D)
    (u w : V) : ℝ :=
  if DCount.T2 G D L u ≤ r ∧ (D:ℝ)/r ≤ TL G D L w then
    if P.edge u w i then 1 else 0 else 0

theorem ticket_pos (G : Graph V) (P : Color V D) (L : V → ℝ) (r : ℝ) (i : Fin D)
    (u w : V) : 0 ≤ ticket G P L r i u w :=
  ite_nonneg (ite_nonneg zero_le_one le_rfl) le_rfl

theorem ticket_sum (G : Graph V) (P : Color V D) (y : V) (L : V → ℝ) (r : ℝ) (i : Fin D) :
    selected P (listed G D y L r) i = ∑ u ∈ G.N y, ∑ w ∈ G.N u, ticket G P L r i u w := by
  rw [selected,listed,sum_filter]
  exact walks_sum G y (ticket G P L r i)

theorem reserved_row (h : G.Critical D) (hd : 64 ≤ D) (lp : ∀ t, 0 ≤ L t)
    (cap : ∀ t, L t ≤ G.p D t) (hr : 0 < r) (P : Color V D) (u : V) (i : Fin D) :
    (∑ w ∈ G.N u, if P.edge u w i then ∑ t ∈ G.N w, L t else 0) ≤
      (D:ℝ)^2/r*(DCount.T2 G D L u + 1) + (D:ℝ)^2*∑ w ∈ G.N u, ticket G P L r i u w := by
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have j0 := T2_pos G D lp u
  have pos : 0 ≤ (D:ℝ)^2/r*(DCount.T2 G D L u + 1) := by positivity
  have add := mul_nonneg (sq_nonneg (D:ℝ))
    (sum_nonneg (s := G.N u) fun w _ => ticket_pos G P L r i u w)
  by_cases ex : ∃ w ∈ G.N u, P.edge u w i
  · obtain ⟨w,hw,uw⟩ := ex
    rw [sum_eq_single_of_mem w hw,if_pos uw]
    · by_cases hi : DCount.T2 G D L u ≤ r
      · by_cases lw : (D:ℝ)/r ≤ TL G D L w
        · have q : 1 ≤ ∑ w ∈ G.N u, ticket G P L r i u w := by
            refine le_trans ?_ (single_le_sum (fun w _ => ticket_pos G P L r i u w) hw)
            rw [ticket,if_pos ⟨hi,lw⟩,if_pos uw]
          exact (row_cap h cap w).trans ((le_mul_of_one_le_right (sq_nonneg _) q).trans
            (le_add_of_nonneg_left pos))
        · refine le_trans ?_ (le_add_of_nonneg_right add)
          have b := (div_le_iff₀ dp).mp (le_of_not_ge lw)
          refine b.trans ?_
          rw [div_mul_eq_mul_div,← sq]
          exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left j0)
      · refine (row_cap h cap w).trans (le_trans ?_ (le_add_of_nonneg_right add))
        have b : r ≤ DCount.T2 G D L u + 1 :=
          (le_of_not_ge hi).trans (le_add_of_nonneg_right zero_le_one)
        exact le_trans (le_of_eq (div_mul_cancel₀ _ hr.ne').symm)
          (mul_le_mul_of_nonneg_left b (by positivity))
    · exact fun z _ ne => if_neg fun uz => ne (P.det uz uw)
  · rw [sum_eq_zero (fun w hw => if_neg (fun uw => ex ⟨w,hw,uw⟩))]
    exact add_nonneg pos add

theorem reserved_point (h : G.Critical D) (hd : 64 ≤ D) (lp : ∀ t, 0 ≤ L t)
    (cap : ∀ t, L t ≤ G.p D t) (hr : 0 < r) (P : Color V D)
    {A : Finset V} (sub : A ⊆ G.N y) (i : Fin D) :
    reserved G P L A i ≤
      (D:ℝ)^2/r*((∑ u ∈ A, DCount.T2 G D L u) + D) +
      (D:ℝ)^2*selected P (listed G D y L r) i := by
  have m := sum_le_sum (s := A) fun u _ => reserved_row h hd lp cap hr P u i
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at m
  rw [ticket_sum]
  refine m.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Nat.cast_le.mpr ((card_le_card sub).trans (h.cap y)))) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
  exact sum_le_sum_of_subset_of_nonneg sub fun u _ _ =>
    sum_nonneg fun w _ => ticket_pos G P L r i u w

end
end V6.FailOmit
