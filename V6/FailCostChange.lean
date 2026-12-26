import V6.FailChangeWeightBudget
import V6.FailDrawByLabel

/-! The absolute free entries in each membership pattern yield the
same distribution of colorings after the prescribed changes. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

theorem left_mem (hi : i ∈ A) (g d : Fin D) : left A g d i ∈ A := by
  unfold left
  split <;> first | assumption | split <;> assumption

theorem right_mem (hi : i ∈ A) (hj : j ∈ A.erase i) (g d : Fin D) :
    right A g d i j ∈ A := by
  have h := (mem_erase.mp hj).2
  unfold right
  split <;> split <;> assumption

theorem mean_convert (blank : P.Blank x y) (ha : A = P.missing x) (hi : i ∈ A)
    (d : Fin D) (f : Color V D → ℝ) :
    mean (fun Q : Space P x y => f (Row.convert Q.val x d i)) =
      mean (fun Q : Space P x y => f Q.val) := by
  unfold mean Row.convert
  simp_rw [space_A]
  by_cases m : d ∈ P.missing x
  · simp [m]
  simp only [if_neg m]
  exact congrArg (· / (Fintype.card (Space P x y):ℝ))
    (Equiv.sum_comp (perm blank (i:=i) (mem_missing.mp (ha ▸ hi)) d) (fun Q => f Q.val))

theorem mean_post (blank : P.Blank x y) (ha : A = P.missing x)
    (hi : i ∈ A) (hj : j ∈ A) (g d : Fin D) (f : Color V D → ℝ) :
    mean (fun Q : Space P x y => f (Dispatch.post Q.val x g d i j)) =
      mean (fun Q : Space P x y => f Q.val) := by
  unfold mean
  rw [Dispatch.sum_post blank (ha ▸ hi) (ha ▸ hj)]

theorem avg_eq {f q : Fin D → Fin D → ℝ}
    (eq : ∀ i ∈ A, ∀ j ∈ A.erase i, f i j = q i j) :
    avg A f = avg A q := by
  unfold avg
  exact congrArg (· / _) (sum_congr rfl fun i hi => sum_congr rfl (eq i hi))

def weight (θ : Color V D → ℝ) (s : Bool) (P : Color V D) :=
  if s then 1 else 1+θ P

def heavier (θ H : Color V D → ℝ) (s : Bool) (P : Color V D) :=
  weight θ s P * H P

theorem table_change (blank : P.Blank x y) (ha : A = P.missing x)
    (θ H : Color V D → ℝ) :
    mean (fun Q : Space P x y => tableSum Q.val x A θ H) =
      ∑ d, ∑ g ∈ Aᶜ, byLabel A
        (fun s => sweepLoss P x y (heavier θ H s) g) g d := by
  unfold tableSum
  simp_rw [mean_finsum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun g _ => ?_
  rw [mean_avg]
  apply avg_eq
  intro i hi j hj
  let u := left A g d i
  let v := right A g d i j
  by_cases ne : u ≠ v
  · have eq := mean_convert blank ha (left_mem hi g d) d (fun C =>
      heavier θ H (decide (d ∈ A)) C * ((Late.lost C x g u v).card:ℝ))
    simp only [u,v] at ne eq
    simpa only [heavier,weight,decide_eq_true_eq,if_pos ne,sweepLoss] using eq
  simp only [u,v] at ne
  simp [ne,mean]

theorem row_change (blank : P.Blank x y) (ha : A = P.missing x)
    (θ : Color V D → ℝ) :
    mean (fun Q : Space P x y => rowSum Q.val x A θ) =
      ∑ d, ∑ g, ∑ β ∈ Aᶜ, byLabel A
        (fun s i j => sweepLoss P x y (weight θ s) β j i) g d := by
  unfold rowSum
  simp_rw [mean_finsum]
  refine sum_congr rfl fun d _ => sum_congr rfl fun g _ => sum_congr rfl fun β _ => ?_
  rw [mean_avg]
  apply avg_eq
  intro i hi j hj
  let u := left A g d i
  let v := right A g d i j
  by_cases ne : u ≠ v
  · have eq := mean_post blank ha (left_mem hi g d) (right_mem hi hj g d) g d
      (fun C => weight θ (decide (d ∈ A)) C * ((Late.lost C x β v u).card:ℝ))
    simp only [u,v] at ne eq
    simpa only [weight,decide_eq_true_eq,if_pos ne,sweepLoss] using eq
  simp only [u,v] at ne
  simp [ne,mean]

end
end V6.FailDraw
