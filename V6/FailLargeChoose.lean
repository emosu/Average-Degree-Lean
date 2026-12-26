import V6.FailLargeLimits
import V6.JointUniform

/-! The growing range chooses a level after taking the smaller of
the logarithmic cutoff and the square root of the deficiency. -/
namespace V6.FailWalk.Large
open Color Finset Loss Persist Graph Graph.Chain DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D l n : ℕ} {G : Graph V} {P : Color V D}
  {x y : V} {e : Fin D} {A : Finset (Fin D)}

def Drop (P : Color V D) (x y : V) (e : Fin D) (A : Finset (Fin D)) (n l : ℕ) :=
  mean (fun Q : Space P x y => countZ Q.val x y e A n) ≤
    mean (fun Q : Space P x y => countZ Q.val x y e A (n+1)) + 2*D/l

theorem choose (P : Color V D) (x y : V) (e : Fin D) (A : Finset (Fin D)) (hl : 80 ≤ l) :
    ∃ n : ℕ, 40 ≤ n ∧ l/2 ≤ n ∧ n < l ∧ Drop P x y e A n l := by
  obtain ⟨n,h,u,d⟩ := choose_level P x y e false A A (by omega : 0 < l)
  exact ⟨n,by omega,h,u,d⟩

def dest (P : Color V D) (x y : V) (e : Fin D) (A : Finset (Fin D)) (n : ℕ) :=
  mean (fun Q : Space P x y =>
    ((Q.val.destSet x y (Q.val.failures x y e false A A (n+1))).card:ℝ)/D)

theorem meanZ_eq (B : Large G P x y e A n false) :
    B.meanZ = 1 - dest P x y e A n := by
  have h := destSet_rate (fun Q : Space P x y => Q.val.failures x y e false A A (n+1))
    B.chosen B.fw (fun Q => marks_subset_failures _ _ _ _ _ _ _)
  unfold meanZ dest
  simp only [B.SZ_eq,Bool.false_eq_true,if_false]
  rw [mean_div,mean_div,h,sub_sub_cancel]

theorem dest_primed (G : Graph V) (ha : A = P.missing x) (e : Fin D) (n : ℕ) :
    dest P x y e A n = mean (fun Q : Space P x y =>
       ((Joint.primed G Q.val x y e false A (n+1)).card:ℝ)/D) := by
  simp [dest,Joint.primed,Joint.kept,Joint.candidates,DCount.space_A,ha]

def levels (D k : ℕ) := ⌊min (Real.sqrt ((k:ℝ)-1)) (Real.log D)⌋₊

theorem level_ok (crit : G.Critical D) (frame : Frame G P x y)
    (hn : n < levels D (P.missing x).card) :
    ((n+1:ℕ):ℝ) ≤ Real.log D ∧ ((n+1:ℕ):ℝ) ≤ Real.sqrt (G.p D x) := by
  have dp : (1:ℝ) ≤ D := by exact_mod_cast ((crit.deg_pos x).trans_le (crit.cap x))
  rw [levels,Joint.start_card crit frame,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hn
  have h := (Nat.cast_le.mpr hn : ((n+1:ℕ):ℝ) ≤ _).trans
    (Nat.floor_le (le_min (Real.sqrt_nonneg _) (Real.log_nonneg dp)))
  exact ⟨h.trans (min_le_right _ _),h.trans (min_le_left _ _)⟩

theorem joint {T ε : ℝ} {D₀ m₀ : ℕ} (u : Joint.JointUniform T ε D₀ m₀)
    (hd : D₀ ≤ D) (crit : G.Critical D) (frame : Frame G P x y) (he : P.miss y e)
    (hm : m₀ ≤ G.p D x) (hn : n < levels D (P.missing x).card) :
    Joint.ActiveEvent G P x y e false (P.missing x) (n+1) T ε := by
  obtain ⟨h,k⟩ := level_ok crit frame hn
  exact u (R:=P.missing x) hd crit frame he h (by simp) (fun _ => ⟨rfl,rfl,hm,k⟩)

open Filter

theorem eventually_capped {δ : ℝ} (dp : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ D k : ℕ, N ≤ D → N ≤ k →
      64 ≤ D ∧ 200 ≤ k ∧ 271 ≤ ε*k ∧ 80 ≤ levels D k ∧
      Batch.factor D 0 ≤ 1/4 ∧ Batch.coverFee D 0 ≤ 1 ∧ FailOmit.rate 3 200 D ≤ 1 ∧
      err D k (levels D k) ε ≤ δ := by
  obtain ⟨ε,ep,N,good⟩ := eventually_err (half_pos dp)
  obtain ⟨b,big⟩ := exists_nat_gt (max 80 (240/δ))
  obtain ⟨b₀,bδ⟩ := max_lt_iff.mp big
  obtain ⟨D₀,cut⟩ := eventually_atTop.1 (FailOmit.cutoff_top.eventually_ge_atTop b)
  refine ⟨ε,ep,max (max N D₀) (b^2+1),?_⟩
  intro D k hd hk
  obtain ⟨d,k₀,ke,_,a,c,r,u⟩ := good D k (by omega) (by omega)
  have high := cut D (by omega)
  unfold FailOmit.cutoff at high
  have root : (b:ℝ) ≤ Real.sqrt ((k:ℝ)-1) := by
    have cap : (b:ℝ)^2 + 1 ≤ k := by exact_mod_cast (show b^2+1 ≤ k by omega)
    exact (Real.le_sqrt (Nat.cast_nonneg b) (by linarith [sq_nonneg (b:ℝ)])).mpr (by linarith)
  have dp' : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have sz : b ≤ levels D k := by
    unfold levels
    exact Nat.le_floor (le_min root (high.trans (Nat.floor_le (Real.log_nonneg dp'))))
  have bnd : (80:ℕ) ≤ levels D k := le_trans (by exact_mod_cast b₀.le) sz
  have small : 120/(levels D k:ℝ) ≤ δ/2 := by
    have pos : (0:ℝ) < levels D k := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ pos]
    have h := (div_lt_iff₀ dp).mp (bδ.trans_le (Nat.cast_le.mpr sz))
    linarith only [h]
  refine ⟨d,k₀,ke,bnd,a,c,r,?_⟩
  unfold err at u ⊢
  linarith only [u,small,show (0:ℝ) ≤ 120/⌊Real.log D⌋₊ by positivity]

end
end V6.FailWalk.Large
