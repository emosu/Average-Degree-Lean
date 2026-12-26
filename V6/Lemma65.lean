import V6.Proposition64
import V6.FailMarks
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
set_option maxHeartbeats 2800000
variable {β u ε : ℝ} {L : V → ℝ} {marks : Bool}
open Batch Filter Large
variable {δ : ℝ}


def loadWeight (G : Graph V) (D : ℕ) (x : V) :=
  Weights.R (G.p D x) + Weights.ell D (G.p D x)

theorem load_bounds (hd : 20 ≤ D) (G : Graph V) (x : V) :
    0 ≤ loadWeight G D x ∧ loadWeight G D x ≤ reference G D x ∧
      loadWeight G D x ≤ (2/3)*(D:ℝ) := by
  have d : (20:ℝ) ≤ D := by exact_mod_cast hd
  unfold loadWeight Weights.R Weights.ell Weights.L₀ reference
  by_cases h : 13 ≤ G.p D x
  · have m : 13 ≤ (G.p D x:ℝ) := by exact_mod_cast h
    rw [if_neg (by omega),if_pos h,Nat.cast_sub (by omega : 1 ≤ G.p D x),Nat.cast_one]
    rcases le_total (G.p D x:ℝ) (2*D/3) with p|p
    · rw [min_eq_left p]; exact ⟨by linarith,by linarith,by linarith⟩
    · rw [min_eq_right p]; exact ⟨by linarith,by linarith,by linarith⟩
  rw [if_neg h,add_zero]
  split
  · rename_i p
    have a : 3 ≤ (G.p D x:ℝ) := by exact_mod_cast p.1
    have b : (G.p D x:ℝ) ≤ 12 := by exact_mod_cast p.2
    rw [Nat.cast_sub (by omega : 1 ≤ G.p D x),Nat.cast_one]
    exact ⟨by linarith,le_rfl,by linarith⟩
  exact ⟨le_rfl,by positivity,by positivity⟩

def MarksBound (D : ℕ) (δ : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] {G : Graph V} {P : Color V D} {x y : V},
    G.Critical D → Frame G P x y → (G.deg x:ℝ)/D ≤ 1/3 →
    Uni.markAvg P x y (fun z => T2 G D (loadWeight G D) z + (G.p D z:ℝ)) ≤
      Weights.J₀ (G.deg x/(D:ℝ)) + δ

theorem lemma_6_5 (dp : 0 < δ) : ∀ᶠ D : ℕ in atTop, MarksBound D δ := by
  have ep : 0 < δ/4 := by positivity
  obtain ⟨N,H⟩ := eventual_walk ep
  obtain ⟨b,bp⟩ := exists_nat_gt (1/(δ/4))
  filter_upwards [eventually_ge_atTop (2*N+20+b)] with D hd
  intro V inst G P x y crit frame low
  have d : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  obtain ⟨e,he⟩ := exists_miss_end frame.B.empty ((frame.deg _).trans_le (crit.cap _))
  have hk : N ≤ (P.missing x).card := by
    rw [Joint.start_card crit frame,Graph.p]
    have h : 3*G.deg x ≤ D := by
      rw [div_le_iff₀ d] at low
      exact_mod_cast (show 3*(G.deg x:ℝ) ≤ D by linarith)
    omega
  have good := H D (P.missing x).card (by omega) hk
  obtain ⟨n,nn,_,_,drop⟩ := Large.choose P x y e (P.missing x) good.1
  obtain ⟨B⟩ := Large.make frame he n true
  have ht := load_bounds (by omega : 20 ≤ D) G
  have ub := good.2 B crit frame rfl nn drop (loadWeight G D) (2/3) 1
    (fun t => (ht t).1) (fun t => (ht t).2.1) (ht x).2.2 zero_le_one le_rfl
  have small : 1/(D:ℝ) ≤ δ/4 := by
    rw [div_le_iff₀ d,mul_comm]
    exact (div_le_iff₀ ep).mp (bp.le.trans (Nat.cast_le.mpr (by omega)))
  exact (B.marks_step crit frame low small ub).trans_eq (by ring)

end
end V6.FailWalk