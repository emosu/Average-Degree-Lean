import V6.FailBatchRough
import V6.Partition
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

def qRate (P : Color V D) (x y : V) (e : Fin D) (A I : Finset (Fin D)) (n : ℕ) :=
  mean (fun Q : Space P x y =>
    ((Q.val.destSet x y (fixedZ Q.val x y e A I n)).card:ℝ)/D)

theorem dest_bound (Q : Space P x y) :
    (B.SZ Q).card + (Q.val.destSet x y (B.SZ Q)).card ≤ D := by
  let U := B.SZ Q
  let T := univ.filter (fun c => ∃ z ∈ U, Q.val.edge y z c)
  have cap : U.card ≤ T.card := by
    refine card_le_card_of_injOn (B.q Q).A ?_ ?_
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _,z,hz,(B.q Q).edge hz⟩
    · intro z hz t ht eq
      have ed := (B.q Q).edge hz
      rw [eq] at ed
      exact Q.val.det ed ((B.q Q).edge ht)
  let V' := Q.val.destSet x y U
  have col (v : V) (hv : v ∈ V') : ∃ c, Q.val.edge x v c ∧ c ∈ Tᶜ := by
    obtain ⟨c,ed,no⟩ := (mem_filter.mp hv).2
    refine ⟨c,ed,mem_compl.mpr fun h => ?_⟩
    obtain ⟨z,hz,zz⟩ := (mem_filter.mp h).2
    exact no z hz zz
  have cap' : V'.card ≤ Tᶜ.card := by
    refine card_le_card_of_injOn (fun v => if h : v ∈ V' then (col v h).choose else e) ?_ ?_
    · intro v hv
      simp only [dif_pos (show v ∈ V' from hv)]
      exact (col v hv).choose_spec.2
    · intro z hz t ht eq
      simp only [dif_pos (show z ∈ V' from hz),dif_pos (show t ∈ V' from ht)] at eq
      have ed := (col z hz).choose_spec.1
      rw [eq] at ed
      exact Q.val.det ed (col t ht).choose_spec.1
  exact (Nat.add_le_add cap cap').trans_eq (by rw [card_add_card_compl,Fintype.card_fin])

theorem μ_q (hd : 0 < D) : B.meanZ ≤ 1 - qRate P x y e A I n := by
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr hd
  unfold qRate
  rw [← mean_diff]
  unfold meanZ mean
  refine div_le_div_of_nonneg_right (sum_le_sum fun Q _ => ?_) (Nat.cast_nonneg _)
  rw [le_sub_iff_add_le,← add_div,div_le_one dp,← Nat.cast_add, Nat.cast_le,← B.SZ_eq Q]
  exact B.dest_bound Q

theorem tests_net (crit : G.Critical D) (frame : Frame G P x y) (sub : I ⊆ A)
    (hm : 11 ≤ I.card) (hl : 0 < l)
    (drop : mean (fun q : Space P x y => prev q.val x y e A I n) ≤
      mean (fun q : Space P x y => prev q.val x y e A I (n+1)) + 2*D/l) :
    let t := param I
    B.costs + B.tf ≤ (2-Weights.ω t)/Weights.R₀ t*B.meanZ +
      Weights.B t/Weights.R₀ t + 6/(l:ℝ) := by
  intro t
  have mp : 11 ≤ (I.card:ℝ) := by exact_mod_cast hm
  have p := Weights.pair_tests _ mp
  have pr : 0 < Weights.R₀ t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) p.1
  have bound := B.bound crit frame sub hm drop
  apply le_of_mul_le_mul_left _ pr
  rw [mul_add,mul_add,mul_add,← mul_assoc,mul_div_cancel₀ _ pr.ne',mul_div_cancel₀ _ pr.ne']
  have fee := mul_le_mul_of_nonneg_right p.1 (by positivity : (0:ℝ) ≤ 6/(l:ℝ))
  have paid := mul_le_mul_of_nonneg_right (r_le_b mp p) (B.controls crit).2.2.1
  dsimp only [t,param] at bound ⊢
  rw [show (1:ℝ)/3*(6/(l:ℝ)) = 2/l by ring] at fee
  linarith only [bound,paid,fee]

end Batch

end
end V6.FailWalk