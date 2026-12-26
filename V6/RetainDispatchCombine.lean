import V6.RetainDispatchSets

/-! Combine the disjoint classes of terminals before bounding the actual
losses by the direct table count. -/
namespace V6.DCount.Dispatch
open Color Finset Row Row.Retain Initial
open scoped Classical
noncomputable section
variable {V L : Type} {D : ℕ}

theorem two_lists {u h c f₁ f₂ f e e' z r : ℝ}
    (split : u + h = c) (pos : 0 ≤ r) (sub : f₁ + f₂ ≤ f)
    (one : u ≤ f₁/r + e) (two : h ≤ f₂/r + e' + z) :
    c ≤ f/r + (e+e') + z := by
  have q := div_le_div_of_nonneg_right sub pos
  rw [add_div] at q
  linarith

theorem one_list {u h c f₁ f₂ f e z r : ℝ}
    (split : u + h = c) (pos : 0 ≤ r) (sub : f₁ + f₂ ≤ f)
    (one : u ≤ f₁/r + e) (two : h ≤ f₂/r + z) :
    c ≤ f/r + e + z := by
  simpa using two_lists (e' := 0) split pos sub one (by simpa using two : h ≤ f₂/r + 0 + z)

theorem bound_one [DecidableEq L] {U : Finset V} {A : Finset L} {d : L} (hd : d ∈ A)
    (B Z : L → Finset V) (cover : ∀ i ∈ A.erase d, U ⊆ B i ∪ Z i) :
    (U.card:ℝ) * ((A.card:ℝ)-1) ≤ (∑ i ∈ A.erase d, ((U ∩ B i).card:ℝ)) +
      ∑ i ∈ A.erase d, ((Z i).card:ℝ) := by
  have step (i) (hi : i ∈ A.erase d) : (U.card : ℝ) ≤ ((U ∩ B i).card:ℝ) + (Z i).card := by
    have s : U ⊆ (U ∩ B i) ∪ Z i := fun _ h =>
      mem_union.mpr ((mem_union.mp (cover _ hi h)).imp_left fun m => mem_inter.mpr ⟨h,m⟩)
    exact_mod_cast (card_le_card s).trans (card_union_le _ _)
  have h := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hd,Nat.cast_sub (card_pos.mpr ⟨d,hd⟩ : 1 ≤ A.card),
    Nat.cast_one,mul_comm,sum_add_distrib] at h
  exact h

theorem bound_two [DecidableEq L] {U : Finset V} {A : Finset L}
    (B Z : L → L → Finset V) (cover : ∀ i ∈ A, ∀ j ∈ A.erase i, U ⊆ B i j ∪ Z i j) :
    (U.card:ℝ) * ((A.card:ℝ)*(A.card-1)) ≤
      (∑ i ∈ A, ∑ j ∈ A.erase i, ((U ∩ B i j).card:ℝ)) +
      ∑ i ∈ A, ∑ j ∈ A.erase i, ((Z i j).card:ℝ) := by
  have h := sum_le_sum (s := A) (fun i hi => bound_one (U := U) hi (B i) (Z i) (cover i hi))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at h
  exact (show (U.card:ℝ) * ((A.card:ℝ)*(A.card-1)) =
    (A.card:ℝ) * ((U.card:ℝ)*((A.card:ℝ)-1)) by ring).le.trans h

variable [Fintype V]

theorem bad_total (P : Color V D) (x y z : V) (F : Finset (Fin D)) (a e g d : Fin D)
    (M : Finset L) (B : L → Finset V) :
    (∑ i ∈ M, (((targets P x y z F a e g d \ held P x y z F a e g d) ∩ B i).card:ℝ)) +
      (∑ i ∈ M, ((held P x y z F a e g d ∩ B i).card:ℝ)) ≤ ∑ i ∈ M, ((B i).card:ℝ) := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  exact_mod_cast bad_split P x y z F a e g d (B i)

theorem bad_outer [DecidableEq L] (P : Color V D) (x y z : V) (F : Finset (Fin D)) (a e g d : Fin D)
    (A : Finset L) (B : L → L → Finset V) :
    (∑ i ∈ A, ∑ j ∈ A.erase i,
      (((targets P x y z F a e g d \ held P x y z F a e g d) ∩ B i j).card:ℝ)) +
      (∑ i ∈ A, ∑ j ∈ A.erase i, ((held P x y z F a e g d ∩ B i j).card:ℝ)) ≤
    ∑ i ∈ A, ∑ j ∈ A.erase i, ((B i j).card:ℝ) := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => bad_total P x y z F a e g d _ (B i)

theorem bad_total_inter (P : Color V D) (x y z : V) (F : Finset (Fin D)) (a e g d : Fin D)
    (M : Finset L) (B : L → Finset V) :
    (∑ i ∈ M, (((targets P x y z F a e g d \ held P x y z F a e g d) ∩ B i).card:ℝ)) +
      (∑ i ∈ M, ((held P x y z F a e g d ∩ B i).card:ℝ)) ≤ ∑ i ∈ M, ((targets P x y z F a e g d ∩ B i).card:ℝ) := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := bad_split P x y z F a e g d (targets P x y z F a e g d ∩ B i)
  rw [← inter_assoc,inter_eq_left.mpr sdiff_subset,
    ← inter_assoc,inter_eq_left.mpr held_sub] at h
  exact_mod_cast h

theorem bad_outer_inter [DecidableEq L] (P : Color V D) (x y z : V) (F : Finset (Fin D)) (a e g d : Fin D)
    (A : Finset L) (B : L → L → Finset V) :
    (∑ i ∈ A, ∑ j ∈ A.erase i,
      (((targets P x y z F a e g d \ held P x y z F a e g d) ∩ B i j).card:ℝ)) +
      (∑ i ∈ A, ∑ j ∈ A.erase i, ((held P x y z F a e g d ∩ B i j).card:ℝ)) ≤
    ∑ i ∈ A, ∑ j ∈ A.erase i, ((targets P x y z F a e g d ∩ B i j).card:ℝ) := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => bad_total_inter P x y z F a e g d _ (B i)

theorem split_card (P : Color V D) (x y z : V) (F : Finset (Fin D)) (a e g d : Fin D) :
    ((targets P x y z F a e g d \ held P x y z F a e g d).card:ℝ) +
      ((held P x y z F a e g d).card:ℝ) = ((targets P x y z F a e g d).card:ℝ) := by
  exact_mod_cast target_count P x y z F a e g d

end
end V6.DCount.Dispatch