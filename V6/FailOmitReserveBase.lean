import V6.FailOmitReserveFlip

/-! At any listed row, the concentration lemma supplies sufficiently many
choices of a terminal missing the fixed reserved color. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}
variable {r K : ℝ} {L : V → ℝ} {S : Space P x y → Finset V}

def TL (G : Graph V) (D : ℕ) (L : V → ℝ) (w : V) :=
  (∑ t ∈ G.N w, L t)/(D:ℝ)

def listed (G : Graph V) (D : ℕ) (y : V) (L : V → ℝ) (r : ℝ) :=
  (walks G y).filter fun p => DCount.T2 G D L p.1 ≤ r ∧ (D:ℝ)/r ≤ TL G D L p.2

def reserved (G : Graph V) (P : Color V D) (L : V → ℝ) (S : Finset V) (i : Fin D) :=
  ∑ u ∈ S, ∑ w ∈ G.N u, if P.edge u w i then ∑ t ∈ G.N w, L t else 0

theorem all_sum (f : Frame G P x y) (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ G.p D t)
    (Q : Space P x y) (w : V) :
    (∑ t ∈ G.N w, L t) ≤ (∑ i, Q.val.missesOn (P.allNbr x y w) i) + 2*D := by
  let T := P.allNbr x y w
  have ct : (∑ i, Q.val.missesOn T i) = ∑ t ∈ T, ((Q.val.missing t).card : ℝ) := by
    have count {α : Type} (s : Finset α) (q : α → Prop) [DecidablePred q] :
        ((s.filter q).card : ℝ) = ∑ a ∈ s, if q a then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp only [missesOn, missing, count]
    exact sum_comm
  have sub : (G.N w).filter (fun t => t ≠ x ∧ t ≠ y) ⊆ T := by
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _,(f.E _ _).mpr (mem_N.mp a),b⟩
  have ends : (G.N w).filter (fun t => ¬ (t ≠ x ∧ t ≠ y)) ⊆ {x,y} := by
    intro t ht
    have e := (mem_filter.mp ht).2
    simp only [mem_insert,mem_singleton]
    tauto
  rw [ct,← sum_filter_add_sum_filter_not (G.N w) (fun t => t ≠ x ∧ t ≠ y)]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => lp t)).trans ?_
    exact sum_le_sum fun t _ => (cap t).trans (Nat.cast_le.mpr (Joint.deficit (LowSquare.sample f Q) t))
  · have sz : (((G.N w).filter (fun t => ¬ (t ≠ x ∧ t ≠ y))).card:ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card ends).trans card_le_two
    refine le_trans ?_ (mul_le_mul_of_nonneg_right sz (Nat.cast_nonneg _))
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun t _ => (cap t).trans
      (Nat.cast_le.mpr (by unfold Graph.p; omega))

theorem missing_lower (f : Frame G P x y) (hd : 64 ≤ D)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ G.p D t)
    (hr : 0 < r) (small : 2*r*((D:ℝ)^(2/3:ℝ)+2) ≤ D) (heavy : (D:ℝ)/r ≤ TL G D L w)
    (Q : Space P x y) (ok : Q ∉ P.outliers x y (P.allNbr x y w)) (i : Fin D) :
    (D:ℝ)/(2*r) ≤ Q.val.missesOn (P.allNbr x y w) i := by
  let T := P.allNbr x y w
  have eq (j : Fin D) : Q.val.missesOn T j ≤ Q.val.missesOn T i + (D:ℝ)^(2/3:ℝ) := by
    have a := le_of_not_gt (show ¬ (D:ℝ)^(2/3:ℝ) < |Q.val.missesOn T j - Q.val.missesOn T i|
      from fun h => ok (mem_filter.mpr ⟨mem_univ _,j,i,h⟩))
    linarith only [(abs_le.mp a).2]
  have hs := (all_sum f lp cap Q w).trans (add_le_add (sum_le_sum (s := univ) fun j _ => eq j) le_rfl)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have b := ((le_div_iff₀ dp).mp heavy).trans hs
  have key : (D:ℝ)/r ≤ Q.val.missesOn T i + (D:ℝ)^(2/3:ℝ)+2 := by
    apply le_of_mul_le_mul_right _ dp
    linarith only [b]
  have h1 := (div_le_iff₀ hr).mp key
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*r)).mpr
  change (D:ℝ) ≤ Q.val.missesOn T i * (2*r)
  linarith only [h1,small]

end
end V6.FailOmit
