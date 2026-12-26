import V6.FailCostWeighted

/-! Variation along the preparation, with no variation charged on
a step that was skipped. At a fixed choice of entries each intermediate
coloring is again uniform. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

def stepDiff (P : Color V D) (x : V) (θ : Color V D → ℝ) (c i : Fin D) :=
  |θ P - θ (P.sweep x i c)|

def prefixVar (P : Color V D) (x : V) (A : Finset (Fin D)) (θ : Color V D → ℝ)
    (g d i j : Fin D) :=
  stepDiff P x θ d i +
    if g ∈ A then 0 else stepDiff P x θ g i + stepDiff P x θ g j

def rowExtra (P : Color V D) (x : V) (A : Finset (Fin D)) (θ : Color V D → ℝ) :=
  ∑ d ∈ Aᶜ, ∑ g, ∑ _β ∈ Aᶜ, avg A fun i j => 2*prefixVar P x A θ g d i j

theorem move_bound (blank : P.Blank x y) (ha : A = P.missing x)
    (hi : i ∈ A) (ho : d ∈ Aᶜ) (θ : Color V D → ℝ) (g j : Fin D) :
    mean (fun Q : Space P x y =>
      2*|θ Q.val - θ (Dispatch.post Q.val x g d (left A g d i) (right A g d i j))|) ≤
    mean (fun Q : Space P x y => 2*prefixVar Q.val x A θ g d i j) := by
  have do' := mem_compl.mp ho
  by_cases gi : g ∈ A
  · simp only [Dispatch.post,Row.convert,space_A,← ha,left,right,if_pos gi,if_neg do',
      prefixVar,add_zero,stepDiff,le_refl]
  simp only [Dispatch.post,finish,Row.convert,space_A,← ha,left,right,if_neg gi,if_neg do',prefixVar]
  let f (Q : Space P x y) := stepDiff Q.val x θ g i
  let h (Q : Space P x y) := stepDiff Q.val x θ g j
  let a := perm blank (i:=i) (mem_missing.mp (ha ▸ hi)) d
  let b := perm blank (i:=i) (mem_missing.mp (ha ▸ hi)) g
  have cost (Q : Space P x y) :
      2*|θ Q.val - θ ((b (a Q)).val.sweep x j g)| ≤
      2*(stepDiff Q.val x θ d i + (f (a Q) + h (b (a Q)))) := by
    have s := abs_sub_le (θ Q.val) (θ (a Q).val) (θ ((b (a Q)).val.sweep x j g))
    have u := abs_sub_le (θ (a Q).val) (θ (b (a Q)).val) (θ ((b (a Q)).val.sweep x j g))
    exact mul_le_mul_of_nonneg_left (s.trans (add_le_add le_rfl u)) (by norm_num)
  unfold mean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (sum_le_sum (s:=univ) fun Q _ => cost Q).trans_eq ?_
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,
    Equiv.sum_comp a f,Equiv.sum_comp a (fun Q => h (b Q)),Equiv.sum_comp b h]
  simp only [sum_add_distrib,f,h]

theorem row_shift (blank : P.Blank x y) (ha : A = P.missing x)
    (hk : 2 ≤ A.card) (θ : Color V D → ℝ) :
    mean (fun Q : Space P x y => rowErr Q.val x A θ) ≤
    mean (fun Q : Space P x y => rowExtra Q.val x A θ) := by
  unfold rowErr rowExtra
  simp_rw [mean_finsum]
  refine sum_le_sum fun d hd => sum_le_sum fun g _ => sum_le_sum fun _ _ => ?_
  rw [mean_avg,mean_avg]
  exact avg_mono hk fun i hi j _ => move_bound blank ha hi hd θ g j

end
end V6.FailDraw
