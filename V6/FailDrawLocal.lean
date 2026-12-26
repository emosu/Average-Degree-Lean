import V6.FailDrawTransfer

/-! Moving the label weight to the image where the two sweeps begin.
These estimates are pointwise in the initial coloring. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}

variable [Fintype V] {θ H : Color V D → ℝ}

theorem stage_local (ha : A = P.missing x) (tn : ∀ C, 0 ≤ θ C)
    (hn : ∀ C, 0 ≤ H C) (hu : ∀ C, H C ≤ D) (cap : quota P x y e l R H)
    (go : g ∉ A) (d : Fin D) (hi : i ∈ A) (hj : j ∈ A.erase i) :
    let u := left A g d i
    let v := right A g d i j
    let C := Row.convert P x d u
    (if d ∈ A then 1 else 1+θ P) * (∑ t, ∑ p ∈ R d t,
      if TableLoss P x y p.1 p.2 t e g d u v l ∧ u ≠ v then (1:ℝ) else 0) ≤
      (if u ≠ v then (if d ∈ A then 1 else 1+θ C)*H C*((Late.lost C x g u v).card:ℝ) else 0)
        + if d ∈ A then 0 else 2*D*|θ P-θ (P.sweep x i d)| := by
  intro u v C
  by_cases ne : u ≠ v
  case neg =>
    simp only [ne,and_false,if_false,sum_const_zero,mul_zero,zero_add]
    split <;> positivity
  simp only [eq_true ne,and_true,if_true]
  have h := stage_count cap d g u v
  by_cases di : d ∈ A
  · simpa only [if_pos di,one_mul,add_zero] using h
  have eq : u = i := by simp [u,left,go,di]
  have eq' : v = j := by simp [v,right,go,di]
  have cx : C.missing x = A := (convert_inside _ _ _ _).trans ha.symm
  have le : ((Late.lost C x g u v).card:ℝ) ≤ 2 :=
    lost_two (by rw [cx,eq]; exact hi) (by rw [cx,eq']; exact (mem_erase.mp hj).2)
      (by rw [cx]; exact go)
  have c : C = P.sweep x i d := by
    unfold C
    rw [eq,Row.convert,if_neg (show d ∉ P.missing x by rwa [← ha])]
  simp only [if_neg di,← c]
  exact shift (tn P) (Nat.cast_nonneg _) le (hn C) (hu C) h

theorem row_local (ha : A = P.missing x) (tn : ∀ C, 0 ≤ θ C)
    (R : Fin D → V → Finset (V × V)) (bo : β ∉ A) (d g : Fin D)
    (hi : i ∈ A) (hj : j ∈ A.erase i) :
    let u := left A g d i
    let v := right A g d i j
    let C := Dispatch.post P x g d u v
    (if d ∈ A then 1 else 1+θ P) * (∑ t, ∑ p ∈ R d t,
      if t ≠ x ∧ RowLoss P x p.1 p.2 t β g d u v ∧ u ≠ v then (1:ℝ) else 0) ≤
      (if u ≠ v then (if d ∈ A then 1 else 1+θ C)*((Late.lost C x β v u).card:ℝ) else 0)
        + if d ∈ A then 0 else 2*|θ P-θ C| := by
  intro u v C
  by_cases ne : u ≠ v
  case neg =>
    simp only [ne,and_false,if_false,sum_const_zero,mul_zero,zero_add]
    split <;> positivity
  simp only [eq_true ne,and_true,if_true]
  have h := row_count P x R d g β u v
  by_cases di : d ∈ A
  · simpa only [if_pos di,one_mul,add_zero] using h
  have eq : u ∈ A := by unfold u left; split; assumption; simpa [di] using hi
  have eq' : v ∈ A := by
    have je := (mem_erase.mp hj).2
    by_cases go : g ∈ A <;> simp [v,right,go,di,hi,je]
  have cx : C.missing x = A := (post_inside _ _ _ _ _ _).trans ha.symm
  have le : ((Late.lost C x β v u).card:ℝ) ≤ 2 :=
    lost_two (by rw [cx]; exact eq') (by rw [cx]; exact eq)
      (by rw [cx]; exact bo)
  have r := shift (u:=θ C) (M:=1) (J:=1) (tn P) (Nat.cast_nonneg _) le
    zero_le_one le_rfl (h.trans_eq (one_mul _).symm)
  simpa only [if_neg di,mul_one] using r

end
end V6.FailDraw
