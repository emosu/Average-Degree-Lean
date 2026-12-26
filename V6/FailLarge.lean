import V6.FailDrawExpectedExtra
import V6.FailBatchData

/-! Both choices of the starting set for the unbounded walk estimates. -/
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {A : Finset (Fin D)} {G : Graph V} {e : Fin D} {l n : ℕ} {marks : Bool}
  {F : Space P x y → Fin D → V → Finset (V × V)} {s : ℝ}
open DCount Persist Graph Graph.Chain FailCover FailOmit

structure Large (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (A : Finset (Fin D)) (n : ℕ) (marks : Bool) where
  ha : A = P.missing x
  q : ∀ Q : Space P x y, Data G Q.val x y e false A n
  actual : ∀ Q, (q Q).Z = Q.val.failures x y e false A A (n+1)
  part : ∀ Q, (q Q).S = if marks then Q.val.marks x y else (q Q).Z

namespace Large
variable (B : Large G P x y e A n marks)

def SZ (Q : Space P x y) := (B.q Q).S
def chosen (Q : Space P x y) := (B.q Q).W
def meanZ := mean (fun Q => (B.SZ Q).card/(D:ℝ))
def tf := mean (fun Q : Space P x y =>
  (Q.val.forcedSet false A (Q.val.failures x y e false A A (n+1)) (B.chosen Q)).card/(D:ℝ))
def massRate (L : V → ℝ) := mean (fun Q => (B.q Q).mass L) / (D:ℝ)^3
def walkRate (L : V → ℝ) := mean (fun Q => ∑ z ∈ B.SZ Q, T2 G D L z) / D
def cost (_B : Large G P x y e A n marks)
    (F : Space P x y → Fin D → V → Finset (V × V)) :=
  mean (fun Q => testCount (F Q)) / (D:ℝ)^3
def restore (F : Space P x y → Fin D → V → Finset (V × V)) :=
  mean (fun Q => FailDraw.restoreCount Q.val x y e n (B.chosen Q) (F Q)) / (D:ℝ)^3

theorem make (frame : Frame G P x y) (he : P.miss y e) (n : ℕ) (marks : Bool) :
    Nonempty (Large G P x y e (P.missing x) n marks) := by
  have q (Q : Space P x y) : ∃ q : Data G Q.val x y e false (P.missing x) n,
      q.Z = Q.val.failures x y e false (P.missing x) (P.missing x) (n+1) ∧
      q.S = if marks then Q.val.marks x y else q.Z := by
    rw [← space_A Q]
    have f := LowSquare.sample frame Q
    have u := (Q.property.2.2 _).mpr he
    cases marks with
    | true =>
      obtain ⟨q,p,r⟩ := Data.marks f u n
      exact ⟨q,r,p⟩
    | false =>
      obtain ⟨q,p,r⟩ := Data.full (fixed:=false) f u (Subset.refl _) (fun _ => rfl) (by simp) n
      exact ⟨q,r,p⟩
  exact ⟨⟨rfl,fun Q => (q Q).choose,fun Q => (q Q).choose_spec.1,
    fun Q => (q Q).choose_spec.2⟩⟩

include B in
theorem first_set (Q : Space P x y) : Q.val.missing x = A :=
  (space_A Q).trans B.ha.symm

theorem fw (Q : Space P x y) :
    Fails Q.val x y e false A A (Q.val.failures x y e false A A (n+1)) (B.chosen Q) := by
  have u := (B.q Q).fail
  rw [B.first_set Q,B.actual Q] at u
  exact u

theorem SZ_eq (Q : Space P x y) : B.SZ Q =
    if marks then Q.val.marks x y else Q.val.failures x y e false A A (n+1) := by
  unfold SZ
  rw [B.part Q, B.actual Q]

theorem meanZ_marks (blank : P.Blank x y) (h : marks = true) :
    B.meanZ = A.card/(D:ℝ) := by
  have heq (Q : Space P x y) : (B.SZ Q).card = A.card := by
    rw [B.SZ_eq,if_pos h,marks_card (blank.transfer Q.property.1),B.first_set]
  unfold meanZ mean
  simp_rw [heq]
  rw [sum_const,nsmul_eq_mul,card_univ,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']

theorem controls (crit : G.Critical D) :
    0 ≤ B.meanZ ∧ B.meanZ ≤ 1 ∧ 0 ≤ B.tf := by
  refine ⟨div_nonneg (sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _),?_,
    div_nonneg (sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)⟩
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr ((crit.deg_pos x).trans_le (crit.cap x))
  unfold meanZ mean
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  calc
    _ ≤ ∑ _Q : Space P x y, (1:ℝ) := sum_le_sum fun Q _ =>
      (div_le_one hd).mpr (Nat.cast_le.mpr ((B.q Q).card crit))
    _ = _ := by simp

end Large
end
end V6.FailWalk
