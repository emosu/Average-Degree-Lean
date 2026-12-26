import V6.FailSuccessBase

/-! Project a success onto the first draw before prescribed entries
are substituted. Even on an inside label the dummy first coordinate
is kept, and the diagonal and the three forbidden colors are removed. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {V : Type} [Fintype V] {D l : ℕ} {P : Color V D} {x y z w t : V}
  {a e β g d i j : Fin D} {A W B : Finset (Fin D)} {p : V × V}
  {U : Fin D → Fin D → Fin D → Prop} {ε : ℝ}

theorem pair_projection (A : Finset (Fin D)) (g : Fin D) (U : Fin D → Fin D → Fin D → Prop)
    (M : Fin D → Fin D → Prop) (B : Finset (Fin D))
    (hk : 2 ≤ A.card) (ok : ∀ d i j, U d (left A g d i) (right A g d i j) →
      i ∉ insert d B → M d i) :
    successes A g U * A.card ≤
      (((univ ×ˢ A).filter (fun p => M p.1 p.2)).card:ℝ) + D*((B.card:ℝ)+1) := by
  have pos : (0:ℝ) < A.card := Nat.cast_pos.mpr (by omega)
  let X (d i : Fin D) : ℝ := if M d i then 1 else 0
  have pt (d i j : Fin D) :
      (if U d (left A g d i) (right A g d i j) then (1:ℝ) else 0) ≤
        X d i + bar (insert d B) i := by
    have a : 0 ≤ X d i := ite_nonneg zero_le_one le_rfl
    have b : 0 ≤ bar (insert d B) i := ite_nonneg zero_le_one le_rfl
    split
    · next u =>
        by_cases m : i ∈ insert d B
        · exact le_trans (le_of_eq (show (1:ℝ) = bar (insert d B) i from (if_pos m).symm))
            (le_add_of_nonneg_left a)
        exact le_trans (le_of_eq (show (1:ℝ) = X d i from (if_pos (ok _ _ _ u m)).symm))
          (le_add_of_nonneg_right b)
    · exact add_nonneg a b
  have step (d : Fin D) :
      avg A (fun i j => if U d (left A g d i) (right A g d i j) then 1 else 0)*A.card ≤
      (∑ i ∈ A, X d i) + ((B.card:ℝ)+1) := by
    have m := avg_mono hk fun i _ j _ => pt d i j
    rw [avg_first hk (fun i => X d i + bar (insert d B) i),sum_add_distrib] at m
    refine ((le_div_iff₀ pos).mp m).trans (add_le_add le_rfl ?_)
    unfold bar
    rw [sum_boole,filter_mem_eq_inter]
    exact_mod_cast (card_le_card inter_subset_right).trans (card_insert_le d B)
  have eq : (∑ d, ∑ i ∈ A, X d i) = (((univ ×ˢ A).filter (fun p => M p.1 p.2)).card:ℝ) := by
    unfold X
    rw [← sum_product' _ _ (fun d i => if M d i then (1:ℝ) else 0),sum_boole]
  have total := sum_le_sum (s := univ) fun d _ => step d
  rw [← sum_mul,sum_add_distrib,eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  exact total

theorem success_dense
    (rest : ∀ d i j, U d i j → Restored P x y z w t a e β g d i j W l)
    (hw : W.card ≤ 1) (hk : 2 ≤ (P.missing x).card) (hkε : 271 ≤ ε*(P.missing x).card)
    (many : ε*D ≤ successes (P.missing x) g U) :
    ε/2*D*(P.missing x).card ≤
      ((FailCover.pairs (P.missing x) (Accepts P x a e W) (w,t)).card:ℝ) := by
  let H := insert e (insert a W)
  have sz : (H.card:ℝ) + 1 ≤ 4 := by
    have u := card_insert_le e (insert a W)
    have v := card_insert_le a W
    exact_mod_cast (show H.card + 1 ≤ 4 by unfold H; omega)
  have m := pair_projection (P.missing x) g U (Accepts P x a e W (w,t)) H hk
    fun d i j u safe => (rest _ _ _ u).accepts
      (fun eq => safe (mem_insert.mpr (.inl eq.symm))) (fun h => safe (mem_insert_of_mem h))
  have b := mul_le_mul_of_nonneg_right many (Nat.cast_nonneg (α := ℝ) (P.missing x).card)
  have c := mul_le_mul_of_nonneg_right hkε (Nat.cast_nonneg (α := ℝ) D)
  have s := mul_le_mul_of_nonneg_left sz (Nat.cast_nonneg (α := ℝ) D)
  unfold FailCover.pairs
  linarith only [m,b,c,s,Nat.cast_nonneg (α := ℝ) D]

end
end V6.FailDraw
