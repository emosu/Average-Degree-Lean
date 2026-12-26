import V6.FailOmitReserveBase
import V6.ForcedMean

/-! An explicit mean bound on the number of listed edges bearing i.
The error is paid separately for each possible listed pair. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}
variable {r K : ℝ} {L : V → ℝ} {S : Space P x y → Finset V}

theorem triple_covers (Q : Space P x y) (E : Finset (V × V)) (i : Fin D) :
    (∑ p ∈ E, if Q.val.edge p.1 p.2 i then Q.val.missesOn (P.allNbr x y p.2) i else 0) ≤
      ∑ j, ∑ t, triple Q.val E i j t := by
  unfold triple
  rw [sum_comm (s := (univ : Finset (Fin D)))]
  have re (t : V) : (∑ j, ∑ p ∈ E,
      if Q.val.edge p.1 p.2 i ∧ Q.val.edge p.2 t j ∧ Q.val.miss t i then (1:ℝ) else 0) =
      ∑ p ∈ E, ∑ j, if Q.val.edge p.1 p.2 i ∧ Q.val.edge p.2 t j ∧ Q.val.miss t i
        then (1:ℝ) else 0 := sum_comm
  simp_rw [re]
  rw [sum_comm (s := (univ : Finset V))]
  apply sum_le_sum
  intro p _
  have pos (t : V) (j : Fin D) : 0 ≤
      if Q.val.edge p.1 p.2 i ∧ Q.val.edge p.2 t j ∧ Q.val.miss t i then (1:ℝ) else 0 :=
    ite_nonneg zero_le_one le_rfl
  split
  · next edge =>
      let T := (P.allNbr x y p.2).filter (fun t => Q.val.miss t i)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ T)
        (fun t _ _ => sum_nonneg fun j _ => pos t j))
      change (T.card:ℝ) ≤ _
      refine le_trans (b := ∑ _ ∈ T, (1:ℝ)) (by simp) ?_
      apply sum_le_sum
      intro t ht
      obtain ⟨ht,m⟩ := mem_filter.mp ht
      obtain ⟨_,a,tx,ty⟩ := mem_filter.mp ht
      have ex : Q.val.adj p.2 t := by
        rcases a with c|c|c
        · exact (Q.property.1 _ _).mpr c
        · exact (ty c.2).elim
        exact (tx c.1).elim
      obtain ⟨j,wt⟩ := ex
      exact le_trans (le_of_eq (if_pos ⟨edge,wt,m⟩).symm)
        (single_le_sum (fun k _ => pos t k) (mem_univ j))
  · exact sum_nonneg fun t _ => sum_nonneg fun j _ => pos t j

def selected (P : Color V D) (E : Finset (V × V)) (i : Fin D) :=
  ∑ p ∈ E, if P.edge p.1 p.2 i then (1:ℝ) else 0

def bad (P : Color V D) (x y : V) (Q : Space P x y) (w : V) : ℝ :=
  if Q ∈ P.outliers x y (P.allNbr x y w) then 1 else 0

theorem bad_mean (f : Frame G P x y) (hd : 64 ≤ D) (w : V) :
    mean (fun Q => bad P x y Q w) ≤ 768^24/(D:ℝ)^6 := by
  unfold mean bad
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  exact lemma_6_1_tail f.B w hd

theorem selected_mean (f : Frame G P x y) (hd : 64 ≤ D)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ G.p D t)
    (hr : 0 < r) (small : 2*r*((D:ℝ)^(2/3:ℝ)+2) ≤ D)
    (heavy : ∀ p ∈ E, (D:ℝ)/r ≤ TL G D L p.2) (i : Fin D) :
    mean (fun Q : Space P x y => selected Q.val E i) ≤
      (2*r/D)*((E.card:ℝ)+4*D) + E.card*(768^24/(D:ℝ)^6) := by
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have mean_bad : mean (fun Q => ∑ p ∈ E, bad P x y Q p.2) ≤ E.card*(768^24/(D:ℝ)^6) := by
    rw [mean_finsum E (fun Q p => bad P x y Q p.2),← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => bad_mean f hd p.2
  have step (Q : Space P x y) : selected Q.val E i ≤
      (∑ p ∈ E, bad P x y Q p.2) + (2*r/D)*(∑ j, ∑ t, triple Q.val E i j t) + 0 := by
    rw [add_zero]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (triple_covers Q E i) (by positivity)))
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    by_cases uw : Q.val.edge p.1 p.2 i
    · rw [if_pos uw,if_pos uw,bad]
      split
      · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (misses_nonneg _ _ _))
      · next ok =>
          rw [zero_add]
          have h := missing_lower f hd lp cap hr small (heavy p hp) Q ok i
          exact le_trans (le_of_eq (by field_simp : 1 = 2*r/(D:ℝ) * ((D:ℝ)/(2*r))))
            (mul_le_mul_of_nonneg_left h (by positivity))
    rw [if_neg uw,if_neg uw,mul_zero,add_zero,bad]
    exact ite_nonneg zero_le_one le_rfl
  have pre := mean_linear_bound (fun Q : Space P x y => selected Q.val E i)
    (fun Q => ∑ p ∈ E, bad P x y Q p.2)
    (fun Q => ∑ j, ∑ t, triple Q.val E i j t) (2*r/D) 0 step
  rw [add_zero,add_comm (mean _)] at pre
  exact pre.trans (add_le_add
    (mul_le_mul_of_nonneg_left (triple_sum P x y E i) (by positivity)) mean_bad)

end
end V6.FailOmit
