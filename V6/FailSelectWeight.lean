import V6.FailSelectSmall

/-! The exceptional sets are bounded pointwise by one uniform maximum.
The same maximum also pays for all common omissions in the row. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}

variable [Fintype V] {S : Finset V} {k : ℕ}
open Real

theorem Base.exception_count (s : Base P x y z w a e β fixed R W l)
    (op : opening P B x y z w a e R W I O) (hd : 2 ≤ D) (sub : X ⊆ S) :
    ((exceptional P x y z w a e β fixed R W I O X).card:ℝ) ≤ 7+3*P.maxMiss S hd := by
  obtain ⟨E,H,cE,cH,cover⟩ := s.exception_cover op X
  let A (g) := X.filter fun t => P.edge w t g
  let T (d) := X.filter fun t => P.miss t d
  have inc : exceptional P x y z w a e β fixed R W I O X ⊆ E.biUnion A ∪ H.biUnion T := by
    intro t ht
    have xt := (mem_filter.mp ht).1
    rcases cover t ht with ⟨g,m,ed⟩ | ⟨d,m,miss⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨g,m,mem_filter.mpr ⟨xt,ed⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨d,m,mem_filter.mpr ⟨xt,miss⟩⟩)
  have ea : (E.biUnion A).card ≤ 7 := by
    calc
      _ ≤ ∑ g ∈ E, (A g).card := card_biUnion_le
      _ ≤ ∑ _g ∈ E, 1 := sum_le_sum fun _ _ => card_le_one.mpr fun _ h _ i =>
        P.det (mem_filter.mp h).2 (mem_filter.mp i).2
      _ ≤ _ := by simpa using cE
  have ht : ((H.biUnion T).card:ℝ) ≤ 3*P.maxMiss S hd := by
    calc
      _ ≤ ∑ d ∈ H, ((T d).card:ℝ) := by exact_mod_cast
        (show (H.biUnion T).card ≤ ∑ d ∈ H, (T d).card from card_biUnion_le)
      _ ≤ ∑ _d ∈ H, P.maxMiss S hd := by
        refine sum_le_sum fun d _ => ?_
        have le : ((T d).card:ℝ) ≤ P.missesOn S d :=
          Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))
        exact le.trans ((le_sup'_iff (color_nonempty hd)).mpr ⟨d,mem_univ _,le_rfl⟩)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast cH) (Joint.Plan.max_nn _ _ _)
  have c := (card_le_card inc).trans (card_union_le _ _)
  have cp := Nat.cast_le (α := ℝ) |>.mpr c
  rw [Nat.cast_add] at cp
  exact cp.trans (add_le_add (by exact_mod_cast ea) ht)

def smallPrice (D k : ℕ) (maxCount : ℝ) :=
  ((k:ℝ)+6)*maxCount + (7+3*maxCount)*(log D)^2

def smallTests (P : Color V D) (x y z w t : V) (a e β : Fin D) (fixed : Bool)
    (R W I O : Finset (Fin D)) (X : Finset V) (g : Fin D) :=
  if t ∈ exceptional P x y z w a e β fixed R W I O X then ∅
  else charges P x w t a e β fixed R W I O g

theorem Base.small_weight (s : Base P x y z w a e β fixed R W l)
    (op : opening P B x y z w a e R W I O) (hd : 2 ≤ D) (sub : X ⊆ S)
    (hk : (excluded P x a e fixed W).card ≤ k) (γ : V → Fin D)
    (terms : ∀ t ∈ X, Terminal P x y z w t (excluded P x a e fixed W) (γ t))
    (L : V → ℝ) (small : ∀ t ∈ X, L t ≤ (log D)^2)
    (cap : ∀ t ∈ X, L t ≤ (((P.missing t).card - 1 : ℕ):ℝ)) :
    (∑ t ∈ X, L t) ≤ (∑ t ∈ X, ((smallTests P x y z w t a e β fixed R W I O X (γ t)).card:ℝ))
      + smallPrice D k (P.maxMiss S hd) := by
  let E := exceptional P x y z w a e β fixed R W I O X
  let H := omissions P x a e β fixed W I O
  let T (t) := smallTests P x y z w t a e β fixed R W I O X (γ t)
  have pt (t) (ht : t ∈ X) :
      L t ≤ ((T t).card:ℝ) + (P.missing t ∩ H).card + (if t ∈ E then (log D)^2 else 0) := by
    by_cases m : t ∈ E
    · rw [if_pos m]
      exact (small t ht).trans (le_add_of_nonneg_left (by positivity))
    rw [if_neg m,add_zero]
    have ot := (ordinary ht (terms t ht) m).2
    apply le_trans (cap t ht)
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    unfold T smallTests
    rw [if_neg m]
    unfold H
    omega
  have es : E ⊆ X := filter_subset _ _
  have h := sum_le_sum pt
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr es,sum_const,nsmul_eq_mul] at h
  have hc : (H.card:ℝ) ≤ (k:ℝ)+6 := by
    exact_mod_cast ((omit_count op β fixed).trans (Nat.add_le_add_right hk 6))
  have price := (Joint.Eta.count P X S sub H hd).trans
    (mul_le_mul_of_nonneg_right hc (Joint.Plan.max_nn _ _ _))
  have exc := mul_le_mul_of_nonneg_right (s.exception_count op hd sub) (sq_nonneg (log D))
  rw [add_assoc] at h
  exact h.trans (add_le_add le_rfl (add_le_add price exc))

end
end V6.FailSelect
