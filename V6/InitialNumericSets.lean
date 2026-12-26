import V6.InitialNumeric
import V6.FreeGapGraph

/-! Per-coloring costs of returns and forbidden colors. -/
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P : Color V D}
  {x y z : V} {e : Fin D} {F : Finset (Fin D)} {α β : ℝ}

variable {W : V → Finset (Fin D)}

theorem Z_missing_sum (f : Frame G P x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) (hw : ∀ z ∈ Z P x y e, FailsAt P x y e z (W z)) :
    ∑ z ∈ Z P x y e, G.p D z ≤ (P.outside x e).card + (Z P x y e \ P.marks x y).card := by
  let U := Z P x y e
  have step (z) (hz : z ∈ U) : G.p D z ≤ (strongAt P x z e).card +
      (if z ∉ P.marks x y then 1 else 0) := by
    rw [← Z_missing_p f (show z ∈ Z P x y e from hz)] 
    by_cases mz : z ∈ P.marks x y
    · simp [mz,mark_strongAt f.B he hk mz]
    rw [if_pos mz]
    have b := (hw z hz).one f.B he hk
    have c := card_sdiff_add_card_eq_card (strongAt_miss (P := P) (x := x) (z := z) (e := e) hk)
    omega
  have b := sum_le_sum step
  have eq : U.filter (· ∉ P.marks x y) = U \ P.marks x y := by ext; simp
  rw [sum_add_distrib,← strong_card hk,sum_boole,eq] at b
  exact b.trans (Nat.add_le_add_right (strong_bound P x e U) _)

theorem Z_witness_sum (hw : ∀ z ∈ Z P x y e, FailsAt P x y e z (W z)) :
    ∑ z ∈ Z P x y e, (W z).card ≤ 2 * (Z P x y e \ P.marks x y).card := by
  let U := Z P x y e
  have step (z) (hz : z ∈ U) :
      (W z).card ≤ (if z ∉ P.marks x y then 2 else 0) := by
    by_cases mz : z ∈ P.marks x y
    · simp [mz,(hw z hz).empty mz]
    rw [if_pos mz]
    exact (hw z hz).card
  have eq : U.filter (· ∉ P.marks x y) = U \ P.marks x y := by ext; simp
  have b := sum_le_sum step
  rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_comm] at b
  exact b

theorem R_marks_size (f : Frame G P x y) (he : P.miss y e)
    (hk : 13 ≤ (P.missing x).card) :
    (Saving.R P x e (P.marks x y) ((P.missing x).card - 1)).card =
      ∑ z ∈ P.marks x y, G.p D z :=
  R_marks_p f he hk (by omega) (le_refl _)

theorem Z_size_eq (h : P.Blank x y) (e : Fin D) :
    (Z P x y e).card + (longV P x y e).card = D ∧
    (Z P x y e \ P.marks x y).card + (P.missing x).card + (longV P x y e).card = D := by
  refine ⟨Z_add_longV h e,?_⟩
  rw [← marks_card h,card_sdiff_add_card_eq_card (marks_Z P x y e),Z_add_longV h]

end
end V6.DCount.Initial
