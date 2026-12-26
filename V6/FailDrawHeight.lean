import V6.FailDrawUsable

/-! Double counting the exceptional triples with a uniform first color. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}
variable [Fintype V] {wit : V → Finset (Fin D)}

variable {ε : ℝ}

theorem meanHeight_average (ha : A = P.missing x) (kh : 200 ≤ A.card)
    (ep : 0 < ε) (big : 200 ≤ ε*D) (y : V) (hb : β ∉ A) (s : Bool) :
    avg A (meanHeight P x y β ⌈ε*D⌉₊ s) ≤ 800/ε/A.card := by
  subst A
  have u := Restore.uniform_height hb kh ep big (fun _ => Equiv.refl (Space P x y))
  rw [mean_finsum] at u
  unfold meanHeight
  rw [avg_first (by omega : 2 ≤ (P.missing x).card) (fun i => mean (fun Q : Space P x y =>
     Restore.height Q.val x β i ⌈ε*D⌉₊))]
  exact u

theorem mean_height (blank : P.Blank x y) (ha : A = P.missing x) (kh : 200 ≤ A.card)
    (ep : 0 < ε) (big : 200 ≤ ε*D) :
    mean (fun Q : Space P x y => heightCost Q.val x A ⌈ε*D⌉₊) ≤
      (D:ℝ)^3*(800/ε/A.card) := by
  unfold heightCost
  simp_rw [mean_finsum,mean_tip blank ha]
  have one (β) (hb : β ∈ Aᶜ) :
      (∑ d, ∑ g, byLabel A (meanHeight P x y β ⌈ε*D⌉₊) g d) ≤
      (D:ℝ)^2*(800/ε/A.card) := by
    have eq : (A.card:ℝ) + Aᶜ.card = D := by exact_mod_cast (show A.card + Aᶜ.card = D by simp)
    have nonneg : ∀ s i j, 0 ≤ meanHeight P x y β ⌈ε*D⌉₊ s i j :=
      fun _ _ _ => div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have qa := meanHeight_average ha kh ep big y (mem_compl.mp hb)
    refine (label_row (by omega : 2 ≤ A.card) _ nonneg).trans ?_
    rw [sq,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    conv_rhs => rw [← eq,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (qa true) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (qa false) (Nat.cast_nonneg _))
  refine (sum_le_sum one).trans ?_
  rw [sum_const,nsmul_eq_mul,show (D:ℝ)^3 = D*(D:ℝ)^2 by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_univ _).trans (Fintype.card_fin D).le)) (by positivity)

end
end V6.FailDraw
