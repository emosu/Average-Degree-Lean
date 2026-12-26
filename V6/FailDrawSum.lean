import V6.FailDrawOne
import V6.FailPairWalk

/-! The signed first cost subtracts the extra weight on outside
labels only. Both later stages keep that weight. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}

variable [Fintype V] {v : ℝ}

def outsideOnly (A : Finset (Fin D)) (R : Fin D → V → Finset (V × V)) (d : Fin D) (t : V) :=
  if d ∈ A then ∅ else R d t

omit [Fintype V] in
theorem outside_within {G : Graph V} (h : FailWalk.within G X R) (A : Finset (Fin D)) :
    FailWalk.within G X (outsideOnly A R) := by
  intro d t p hp
  unfold outsideOnly at hp
  split at hp
  · contradiction
  exact h d t p hp

def signed (P : Color V D) (x : V) (A : Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) (v : ℝ) :=
  ∑ d, ∑ t, ((outsideOnly A R d t).card:ℝ) * ((1+v)*freq (P.pathRecord x A d) t - v)

theorem signed_tilt (P : Color V D) (x : V) (A : Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) (s z : ℝ) :
    signed P x A R (FailWalk.tilt s z) = FailWalk.netCharge P x A (outsideOnly A R) s z := rfl

theorem signed_zero (P : Color V D) (x : V) (A : Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) :
    signed P x A R 0 = ∑ d, ∑ t, ((R d t).card:ℝ) * FailWalk.f₁ P x A A d t := by
  refine sum_congr rfl fun d _ => sum_congr rfl fun t _ => ?_
  by_cases da : d ∈ A
  · simp [outsideOnly,da,FailWalk.f₁_inside da]
  simp only [outsideOnly,if_neg da,add_zero,one_mul,sub_zero]
  rfl

def rawBill (A : Finset (Fin D)) (R : Fin D → V → Finset (V × V)) (v : ℝ)
    (f : Fin D → V → V × V → Fin D → Fin D → ℝ) :=
  ∑ d, (if d ∈ A then 1 else 1+v) * ∑ t, ∑ p ∈ R d t, avg A (f d t p)

theorem raw (ha : A = P.missing x) (hk : 2 ≤ A.card) (hn : 0 ≤ v) (hu : v ≤ 1)
    (ok : ∀ d t, ∀ p ∈ R d t, Allowed P x y e l d t p) :
    (1-68/A.card)*FailWalk.testCount R ≤ signed P x A R v +
      rawBill A R v (stagePrice P x y e l) + rawBill A R v (rowPrice P x) := by
  unfold FailWalk.testCount signed rawBill
  simp only [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun d _ => sum_le_sum fun t _ => ?_
  let c := if d ∈ A then (1:ℝ) else 1+v
  let F := freq (P.pathRecord x A d) t
  have cp : 0 ≤ c := by unfold c; split <;> linarith
  have cu : c ≤ 2 := by unfold c; split <;> linarith
  have one (p) (hp : p ∈ R d t) :
      1 - 68/(A.card:ℝ) ≤ (c*F - (c-1)) +
        c*avg A (stagePrice P x y e l d t p) + c*avg A (rowPrice P x d t p) := by
    have h := mul_le_mul_of_nonneg_left ((ok _ _ _ hp).average ha hk) cp
    unfold price at h
    have u := mul_le_mul_of_nonneg_right cu (by positivity : 0 ≤ 34/(A.card:ℝ))
    unfold F
    simp only [div_eq_mul_inv] at h u ⊢
    linarith only [h,u]
  have h := sum_le_sum one
  rw [sum_const,nsmul_eq_mul,mul_comm _ (1-68/(A.card:ℝ)),sum_add_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul] at h
  refine h.trans_eq ?_
  by_cases q : d ∈ A
  · have z : F = 0 := FailWalk.f₁_inside q
    simp [outsideOnly,c,q,z]
  simp only [outsideOnly,c,q,if_false,F]
  ring

end
end V6.FailDraw
