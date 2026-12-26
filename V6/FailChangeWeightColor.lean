import V6.FailChangeWeight
import V6.FailPairRow
import V6.FailDrawCost

/-! Varying weights at the two inputs, restricted to the fixed-blank
space and averaged over unrestricted ordered draws. -/
namespace V6.FailDraw
open Color Row DCount Loss Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {P : Color V D} {x y : V}
    {e g β d i j : Fin D} {A : Finset (Fin D)} {H θ : Color V D → ℝ}

theorem mean_avg {Ω : Type} [Fintype Ω] (A : Finset (Fin D))
    (f : Ω → Fin D → Fin D → ℝ) :
    mean (fun Q => avg A (f Q)) = avg A (fun i j => mean (fun Q => f Q i j)) := by
  unfold mean avg
  rw [← sum_div,div_right_comm,sum_comm]
  simp only [← sum_div]
  exact congrArg (· / _) (congrArg (· / _) (sum_congr rfl fun _ _ => sum_comm))

theorem avg_pair (A : Finset (Fin D)) (f : Fin D → Fin D → ℝ) :
    avg A f = pairMean (fun i j : A => f i j) := by
  rw [avg,pairMean,Late.pairs_eq A f]
  simp only [Loss.norm,Loss.d,Fintype.card_coe]

def sweepLoss (P : Color V D) (x y : V) (H : Color V D → ℝ) (g i j : Fin D) :=
  mean fun Q : Space P x y => H Q.val * ((Late.lost Q.val x g i j).card:ℝ)

def swing (P : Color V D) (x : V) (A : Finset (Fin D)) (H : Color V D → ℝ)
    (g : Fin D) := (∑ i ∈ A, |H P-H (P.sweep x i g)|)/(A.card:ℝ)

theorem weighted_color (blank : P.Blank x y) (ha : A = P.missing x)
    (hk : 2 ≤ A.card) (hp : ∀ Q : Space P x y, 0 ≤ H Q.val) (go : g ∈ Aᶜ) :
    avg A (sweepLoss P x y H g) ≤
      mean (fun Q : Space P x y => H Q.val *
        (1-pairMean (linked (Q.val.pathRecord x A g))) + swing Q.val x A H g) := by
  let c : Outside P x := ⟨g,fun m => mem_compl.mp go (ha.symm ▸ mem_missing.mpr m)⟩
  let hi : ∀ c ∈ A, P.miss x c := fun _ h => mem_missing.mp (ha ▸ h)
  let s := trial blank A hi c
  let T := Late.fullTests P x y A
  have h₂ : 2 ≤ Fintype.card A := by rwa [Fintype.card_coe]
  have bound := varying_total s T (fun Q => H Q.val) h₂ hp (Late.all_capacity _)
  unfold sweepLoss
  rw [← mean_avg A (fun Q : Space P x y => fun i j =>
      H Q.val*((Late.lost Q.val x g i j).card:ℝ))]
  unfold mean
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ (bound.trans_eq ?_)
  · refine sum_le_sum fun Q _ => ?_
    rw [avg_pair]
    exact pairMean_mono h₂ (fun i j _ => mul_le_mul_of_nonneg_left
      (Late.lost_le blank c Q hi i j) (hp Q))
  refine sum_congr rfl fun Q _ => ?_
  have eq : Q.val.pathRecord x A g = s.a Q := by
    funext i
    rw [pathRecord,if_neg (mem_compl.mp go)]
    rfl
  dsimp only
  rw [eq,Loss.d,Fintype.card_coe,swing,
    sum_subtype A (fun _ => Iff.rfl) (fun i => |H Q.val-H (Q.val.sweep x i g)|)]
  rfl

end
end V6.FailDraw
