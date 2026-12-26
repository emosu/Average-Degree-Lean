import V6.FailBatch
import V6.FailCoverCount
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
namespace Batch
variable (B : Batch G P x y e A I n) {L : V → ℝ} {K : ℝ}

theorem make (frame : Frame G P x y) (he : P.miss y e) (hi : I ⊆ P.missing x)
    (hm : 11 ≤ I.card) (n : ℕ) : Nonempty (Batch G P x y e (P.missing x) I n) := by
  have q (Q : Space P x y) := Data.full (fixed:=true) (LowSquare.sample frame Q)
    ((Q.property.2.2 _).mpr he) (show I ⊆ Q.val.missing x by rwa [space_A]) (by simp) (fun _ => hm) n
  exact ⟨⟨rfl,fun Q => (q Q).choose,fun Q => (q Q).choose_spec.1,
    fun Q => by rw [(q Q).choose_spec.2,space_A]; rfl⟩⟩

theorem walk_mono (B : Batch G P x y e A I n) (cap : ∀ t, L t ≤ reference G D t) :
    B.walkRate L ≤ B.walkRate (reference G D) := by
  unfold walkRate mean T2
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun q _ => sum_le_sum fun z _ => div_le_div_of_nonneg_right
    (sum_le_sum fun _ _ => sum_le_sum fun t _ => cap t) (by positivity)

theorem rate_controls (crit : G.Critical D) (frame : Frame G P x y) (hd : 64 ≤ D)
    (hr : 0 < cutoff D) (small : 2*cutoff D*((D:ℝ)^(2/3:ℝ)+2) ≤ D)
    (res : (A \ I).card = 3)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ reference G D t)
    (avg : B.walkRate (reference G D) ≤ K) :
    mean (fun Q : Space P x y => reservedSet G Q.val L (B.SZ Q) (A \ I)/(D:ℝ)^3) ≤
      3 * reserveRate K (cutoff D) D ∧
    mean (fun Q : Space P x y => charge G Q.val (B.SZ Q) (B.q Q).omitSet/(D:ℝ)^3) ≤
      FailOmit.rate (3+A.card) K D := by
  rw [mean_div,mean_div]
  have sy (Q) : B.SZ Q ⊆ G.N y := (B.q Q).subset
  constructor
  · have h := reservedSet_mean crit frame hd lp (fun t => (cap t).trans (ref_le G D t))
      hr small sy ((B.walk_mono cap).trans avg) (A \ I)
    simpa only [res,Nat.cast_ofNat] using h
  · refine adaptive_bounded crit frame hd (reference G D) (fun t => Nat.cast_nonneg _)
      (ref_large G D) B.SZ (fun Q => (B.q Q).omitSet) (3+A.card) sy ?_ avg
    intro Q z hz
    have h := (B.q Q).omit_size hz
    simpa only [if_true,B.first_set Q] using h

theorem mass_bound (crit : G.Critical D) (frame : Frame G P x y)
    (hm : 11 ≤ I.card) (hl : 0 < l)
    (sub : I ⊆ A)
    (drop : mean (fun q : Space P x y => prev q.val x y e A I n) ≤
      mean (fun q : Space P x y => prev q.val x y e A I (n+1)) + 2*D/l) :
    B.costs ≤ 15 := by
  have c := B.controls crit
  have m := B.bound crit frame sub hm drop
  have hh : (1:ℝ) ≤ l := by exact_mod_cast hl
  have low : 2/(l:ℝ) ≤ 2 := (div_le_iff₀ (by positivity : 0 < (l:ℝ))).mpr (by linarith)
  have mp : 11 ≤ (I.card:ℝ) := by exact_mod_cast hm
  have test := Weights.pair_tests _ mp
  have pos := b_nonneg mp test
  have hh' := mul_nonneg pos c.2.2.1
  have h := mul_nonneg test.2.1 c.1
  unfold param at m
  by_contra! big
  have high := mul_le_mul_of_nonneg_right test.1 (by linarith : 0 ≤ B.costs)
  linarith only [high,big,m,hh',h,c.2.1,test.2.2.2.2.1,low]

end Batch

end
end V6.FailWalk