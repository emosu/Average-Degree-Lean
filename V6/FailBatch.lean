import V6.FailFixedTests
import V6.FailCoverBase
namespace V6.FailWalk
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]
variable {G : Graph V} {S : Finset V} {R : Fin D → V → Finset (V × V)}
open DCount Persist
variable {e : Fin D} {l n : ℕ}
  {F : Space P x y → Fin D → V → Finset (V × V)}
  {wit : Space P x y → V → Finset (Fin D)}
  {α : ℝ}
open Graph Graph.Chain FailCover FailOmit
set_option maxHeartbeats 2400000

structure Batch (G : Graph V) (P : Color V D) (x y : V) (e : Fin D)
    (A I : Finset (Fin D)) (n : ℕ) where
  ha : A = P.missing x
  q : ∀ Q : Space P x y, Data G Q.val x y e true I n
  whole : ∀ Q, (q Q).S = (q Q).Z
  actual : ∀ Q, (q Q).Z = fixedZ Q.val x y e A I n

namespace Batch
variable (B : Batch G P x y e A I n)

def SZ (Q : Space P x y) := (B.q Q).S
def chosen (Q : Space P x y) := (B.q Q).W
def costs := mean (fun Q => testCount (B.q Q).charged / (D:ℝ)^3)
def meanZ := mean (fun Q => (B.SZ Q).card/(D:ℝ))
def tf := forced P x y e A I n B.chosen
def massRate (L : V → ℝ) := mean (fun Q => (B.q Q).mass L) / (D:ℝ)^3
def walkRate (L : V → ℝ) := mean (fun Q => ∑ z ∈ B.SZ Q, T2 G D L z) / D

theorem SZ_eq (Q : Space P x y) : B.SZ Q = fixedZ Q.val x y e A I n :=
  (B.whole Q).trans (B.actual Q)

include B in
theorem first_set (Q : Space P x y) : Q.val.missing x = A :=
  (space_A Q).trans B.ha.symm

theorem fw (Q : Space P x y) :
    Fails Q.val x y e true A I (fixedZ Q.val x y e A I n) (B.chosen Q) := by
  have u := (B.q Q).fail
  rw [B.first_set Q,B.actual Q] at u
  exact u

theorem count_eq : B.meanZ = μ P x y e A I n := by
  unfold meanZ
  simp_rw [B.SZ_eq]
  rfl

theorem bound (crit : G.Critical D) (frame : Frame G P x y)
    (sub : I ⊆ A) (hm : 11 ≤ I.card)
    (drop : mean (fun q : Space P x y => prev q.val x y e A I n) ≤
      mean (fun q : Space P x y => prev q.val x y e A I (n+1)) + 2*D/l) :
    Weights.R₀ (param I) * B.costs ≤
      (2-Weights.ω (param I)) * B.meanZ + Weights.B (param I) -
      Weights.B (param I) * B.tf + 2/(l:ℝ) := by
  rw [B.count_eq]
  refine fixed_tests (F:=fun Q => (B.q Q).charged) crit frame B.ha sub hm drop B.fw ?_
    (fun Q => (B.q Q).fixed_allowed) ?_
  · exact fun Q => B.SZ_eq Q ▸ (show within G (B.SZ Q) (B.q Q).charged from (B.q Q).within)
  · intro Q
    have u := (B.q Q).prefix
    rwa [B.first_set Q] at u

theorem controls (crit : G.Critical D) :
    0 ≤ B.meanZ ∧ B.meanZ ≤ 1 ∧ 0 ≤ B.tf ∧ B.tf ≤ 1 := by
  have hd := (crit.deg_pos x).trans_le (crit.cap x)
  rw [B.count_eq]
  exact ⟨div_nonneg (sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _),μ_le _ _ _ _ _ _ _ hd,
    div_nonneg (sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _),forced_le _ _ _ _ _ _ _ _ hd⟩

def reference (G : Graph V) (D : ℕ) (t : V) := ((G.p D t - 1 : ℕ):ℝ)

theorem ref_le (G : Graph V) (D : ℕ) (t : V) : reference G D t ≤ G.p D t :=
  Nat.cast_le.mpr (Nat.sub_le _ _)

theorem ref_large (G : Graph V) (D : ℕ) (t : V) (u : (Real.log D)^2 < (G.p D t:ℝ)) :
    (Real.log D)^2-1 ≤ reference G D t := by
  have a : 1 ≤ G.p D t := Nat.cast_pos.mp ((sq_nonneg _).trans_lt u)
  unfold reference
  rw [Nat.cast_sub a, Nat.cast_one]
  exact sub_le_sub_right u.le _

end Batch

end
end V6.FailWalk