import V6.FailSelectWeight

/-! Conditional on the blank, the exceptional costs are uniform in all
choices made after seeing the coloring. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}

open Real Loss
variable [Fintype V]

theorem small_price_mean (blank : P.Blank x y) (hd : 2 ≤ D) (w : V) (k : ℕ) :
    mean (fun Q : Space P x y => smallPrice D k (Q.val.maxMiss (P.smallNbr x y w) hd))
      ≤ smallPrice D k (99*(log D)^2) := by
  let T (Q : Space P x y) := Q.val.maxMiss (P.smallNbr x y w) hd
  let b := (k:ℝ)+6+3*(log D)^2
  let c := 7*(log D)^2
  have eq (v : ℝ) : smallPrice D k v = b*v+c := by unfold smallPrice b c; ring
  have hp : (0:ℝ) < Fintype.card (Space P x y) := Nat.cast_pos.mpr Fintype.card_pos
  change mean (fun Q => smallPrice D k (T Q)) ≤ _
  simp_rw [eq]
  unfold mean
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,add_div,
    mul_div_cancel_left₀ _ hp.ne',mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (lemma_6_1_small blank w hd)
    (by unfold b; positivity)) le_rfl

omit [Fintype V] in
theorem excluded_bound (s : Base P x y z w a e β fixed R W l) :
    (excluded P x a e fixed W).card ≤ 3 + (if fixed then (P.missing x).card else 0) := by
  have h : ((if fixed then P.missing x else ∅) : Finset (Fin D)).card =
      (if fixed then (P.missing x).card else 0) := by split <;> simp
  let U := if fixed then P.missing x else ∅
  have c := (card_insert_le e (insert a (W ∪ U))).trans (Nat.succ_le_succ
    ((card_insert_le a (W ∪ U)).trans (Nat.succ_le_succ (card_union_le W U))))
  exact c.trans (by unfold U; rw [h]; have := s.witness_info.2.2.1; omega)

end
end V6.FailSelect
