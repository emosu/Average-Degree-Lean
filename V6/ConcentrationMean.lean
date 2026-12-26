import V6.ConcentrationMoment
import Mathlib.Data.Finset.Max

/-!
The two expectation conclusions of Lemma 6.1, with explicit constants.
-/
namespace V6.Color
open Finset Real Loss
open scoped Classical
noncomputable section
variable {V : Type} {Δ : ℕ} {P : Color V Δ} {x y : V} {e : ℝ}

theorem mean_affine {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f g : Ω → ℝ) (c k b : ℝ)
    (hk : 0 ≤ k) (hf : ∀ Q, f Q ≤ c + k * g Q)
    (hg : (∑ Q, g Q) ≤ b * Fintype.card Ω) :
    mean f ≤ c + k * b := by
  have hp : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  refine le_trans (sum_le_sum (s := univ) (fun Q _ => hf Q)) ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hg hk]

def allTilt (P : Color V Δ) (S : Finset V) (e : ℝ) : ℝ :=
  ∑ i, ∑ j, P.tilt S i j e

theorem allTilt_le [Fintype V] (he : 0 ≤ e) (hu : e ≤ 1) (S : Finset V) :
    (∑ Q : Space P x y, Q.val.allTilt S e) ≤
      (Δ : ℝ)^2 * Fintype.card (Space P x y) := by
  unfold allTilt
  rw [sum_comm]
  have hl (i : Fin Δ) :
      (∑ Q : Space P x y, ∑ j, Q.val.tilt S i j e) ≤
        (Δ : ℝ) * Fintype.card (Space P x y) := by
    rw [sum_comm]
    simpa [nsmul_eq_mul] using sum_le_sum (s := univ) (fun j _ =>
      tilt_bound (P := P) (x := x) (y := y) he hu S i j)
  have hh := sum_le_sum (s := univ) fun i _ => hl i
  simpa [nsmul_eq_mul, sq, mul_assoc] using hh

theorem tilt_le_allTilt (Q : Color V Δ) (S : Finset V) (i j : Fin Δ) (e : ℝ) :
    Q.tilt S i j e ≤ Q.allTilt S e := by
  refine le_trans (single_le_sum (f := fun k => Q.tilt S i k e)
    (fun k _ => (tilt_pos _ _ _ _ _).le) (mem_univ j)) ?_
  exact single_le_sum (f := fun k => ∑ l, Q.tilt S k l e)
    (fun k _ => sum_nonneg fun l _ => (tilt_pos _ _ _ _ _).le) (mem_univ i)

theorem color_nonempty (hd : 2 ≤ Δ) : (univ : Finset (Fin Δ)).Nonempty := by
  exact ⟨⟨0, by omega⟩, mem_univ _⟩

def maxMiss (P : Color V Δ) (S : Finset V) (hd : 2 ≤ Δ) : ℝ :=
  univ.sup' (color_nonempty hd) (P.missesOn S)

private theorem cheapest (Q : Color V Δ) (S : Finset V) (hd : 2 ≤ Δ)
    (hs : (∑ i, Q.missesOn S i) ≤ (Δ : ℝ)*(log Δ)^2) :
    ∃ j, Q.missesOn S j ≤ (log Δ)^2 := by
  obtain ⟨j, _, hj⟩ := exists_min_image _ (Q.missesOn S) (color_nonempty hd)
  have hh : (Δ : ℝ)*Q.missesOn S j ≤ (Δ : ℝ)*(log Δ)^2 := by
    exact le_trans (by simpa [nsmul_eq_mul] using sum_le_sum (s := univ) hj) hs
  have hp : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  exact ⟨j, le_of_mul_le_mul_left hh hp⟩

private theorem log_lb (hd : 2 ≤ Δ) : (1 : ℝ)/2 ≤ log Δ := by
  have ht : (2 : ℝ) ≤ Δ := by exact_mod_cast hd
  have hp : (0 : ℝ) < Δ := by linarith
  have hh := add_one_le_exp (-log Δ)
  rw [exp_neg, exp_log hp, ← one_div] at hh
  linarith only [hh, (div_le_iff₀ hp).mpr (show (1:ℝ) ≤ (1/2)*Δ by linarith)]

private theorem max_bound (Q : Color V Δ) (S : Finset V) (hd : 2 ≤ Δ)
    (hs : (∑ i, Q.missesOn S i) ≤ (Δ : ℝ)*(log Δ)^2) :
    Q.maxMiss S hd ≤ 3*(log Δ)^2 + 32*log Δ - 8 +
      (16 / (Δ : ℝ)^2) * Q.allTilt S (1/2) := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (color_nonempty hd) (Q.missesOn S)
  obtain ⟨j, hj⟩ := cheapest Q S hd hs
  have hp : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hw := add_one_le_exp ((1/2)/4 * Q.imbalance S i j (1/2) - 2*log Δ)
  rw [exp_sub, two_mul, exp_add, exp_log hp, ← sq] at hw
  have hh := hw.trans (div_le_div_of_nonneg_right
    (tilt_le_allTilt Q S i j (1/2)) (sq_nonneg _))
  rw [maxMiss, hi]
  unfold imbalance at hh
  rw [div_eq_mul_inv (Q.allTilt S (1/2))] at hh
  rw [div_eq_mul_inv (16:ℝ)]
  linarith only [hh,hj,sq_nonneg (log Δ)]

/-- Lemma 6.1, small neighbors. -/
theorem lemma_6_1_small [Fintype V] (h : Blank P x y) (w : V) (hd : 2 ≤ Δ) :
    mean (fun Q : Space P x y => Q.val.maxMiss (P.smallNbr x y w) hd) ≤
      99 * (log Δ)^2 := by
  have hp : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  refine le_trans (mean_affine _ (fun Q : Space P x y =>
    Q.val.allTilt (P.smallNbr x y w) (1/2)) (3*(log Δ)^2 + 32*log Δ - 8)
    (16 / (Δ : ℝ)^2) ((Δ : ℝ)^2) (by positivity)
    (fun Q => max_bound Q.val _ hd (smallNbr_sum h w Q))
    (allTilt_le (by norm_num) (by norm_num) _)) ?_
  rw [div_mul_cancel₀ _ (by positivity)]
  nlinarith [log_lb hd]

private theorem pair_bound (Q : Color V Δ) {S : Finset V} (hs : S.card ≤ Δ)
    (i j : Fin Δ) (r : ℝ) (hr : 1 ≤ r) (hr2 : r^2 = Δ) :
    |Q.missesOn S i - Q.missesOn S j| ≤ r + 4 + 4*r *
      (Q.tilt S i j (1/r) + Q.tilt S j i (1/r)) := by
  have hp : 0 < r := by linarith
  have hh (a b : Fin Δ) :
      Q.missesOn S a - Q.missesOn S b ≤ r + 4 + 4*r * Q.tilt S a b (1/r) := by
    have hu := add_one_le_exp ((1/r)/4 * Q.imbalance S a b (1/r))
    have hb : Q.missesOn S a / r ≤ r :=
      (div_le_iff₀ hp).mpr (by rw [← sq, hr2]; exact misses_le hs Q a)
    have hu' : Q.imbalance S a b (1/r) ≤ 4*r*Q.tilt S a b (1/r) := by
      have hw : Q.imbalance S a b (1/r) / (4*r) ≤ Q.tilt S a b (1/r) := by
        unfold tilt
        rw [show Q.imbalance S a b (1/r) / (4*r) = (1/r)/4 * Q.imbalance S a b (1/r) by ring]
        linarith only [hu]
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < 4*r)).mp hw
    unfold imbalance at hu'
    rw [div_eq_mul_inv] at hb
    rw [one_div] at hu' ⊢
    linarith only [hu',hb]
  rw [abs_sub_le_iff]
  constructor
  · linarith only [hh i j, mul_nonneg hp.le (tilt_pos Q S j i (1/r)).le]
  · linarith only [hh j i, mul_nonneg hp.le (tilt_pos Q S i j (1/r)).le]

/-- Lemma 6.1, mean absolute difference for all neighbors. -/
theorem lemma_6_1_mean [Fintype V] (h : Blank P x y) (w : V) (i j : Fin Δ) (hd : 2 ≤ Δ) :
    mean (fun Q : Space P x y => |Q.val.missesOn (P.allNbr x y w) i -
      Q.val.missesOn (P.allNbr x y w) j|) ≤ 13 * √(Δ : ℝ) := by
  let r := √(Δ : ℝ)
  have hr : 1 ≤ r := by
    have hh : (1 : ℝ) ≤ Δ := by exact_mod_cast (show 1 ≤ Δ by omega)
    simpa only [sqrt_one] using sqrt_le_sqrt hh
  have hp : 0 < r := by linarith
  have h₀ : 0 ≤ 1/r := by positivity
  have h₁ : 1/r ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  let S := P.allNbr x y w
  refine le_trans (mean_affine _ (fun Q : Space P x y =>
      Q.val.tilt S i j (1/r) + Q.val.tilt S j i (1/r)) (r+4) (4*r) 2
      (by positivity) (fun Q => pair_bound Q.val (allNbr_card h w) i j r hr
        (sq_sqrt (Nat.cast_nonneg _))) ?_) ?_
  · rw [sum_add_distrib, two_mul]
    exact add_le_add (tilt_bound h₀ h₁ _ _ _) (tilt_bound h₀ h₁ _ _ _)
  · change _ ≤ 13*r
    linarith

end
end V6.Color
