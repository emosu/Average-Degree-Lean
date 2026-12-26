import V6.ForcedFixed
import V6.ForcedAverage
import V6.ForcedTail

namespace V6.Color
open Row Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P Q R : Color V D} {x y w z v u : V}
    {a b i j η ξ : Fin D} {K F I : Finset (Fin D)}

open Loss Real
variable [Fintype V] {β : ℝ}

/-- Mean over all possible complements of the reserved three-set. -/
def reservations (A : Finset (Fin D)) :=
  powersetCard (A.card-3) (univ : Finset A)

theorem res_pos (A : Finset (Fin D)) : (0 : ℝ) < (reservations A).card := by
  exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr (by simp :
    A.card - 3 ≤ (univ : Finset A).card))

/-- Lemma 6.2, fixed case, including the independent random reserve.
The explicit error is valid at every degree, with no asymptotic hypotheses. -/
theorem price_fixed (h : Blank P x y) (hd : 2 ≤ D) (ha : 4 ≤ (P.missing x).card)
    (good : (∑ z ∈ P.allNbr x y y, ((D - P.deg x y z : ℕ) : ℝ)) ≤ (D : ℝ)*log D)
    (Z : Space P x y → Finset ↥(P.missing x) → Finset V)
    (W : Space P x y → Finset ↥(P.missing x) → V → Finset (Fin D))
    (H : ∀ Q : Space P x y, ∀ S ∈ reservations (P.missing x),
      Fails Q.val x y η true (P.missing x) (labels S) (Z Q S) (W Q S)) (hi : β ≤ 1) :
    mean (fun Q : Space P x y =>
      (∑ S ∈ reservations (P.missing x), ∑ z ∈ Z Q S, price β (D - P.deg x y z)) /
        (reservations (P.missing x)).card) / D ≤
    mean (fun Q : Space P x y =>
      (∑ S ∈ reservations (P.missing x),
        ((Q.val.forcedSet true (P.missing x) (Z Q S) (W Q S)).card : ℝ)) /
        (reservations (P.missing x)).card) / D +
      (P.missing x).card * (log D + 13*Real.sqrt D) / D := by
  let A := P.missing x
  let J := reservations A
  let C := fun Q : Space P x y => (∑ S ∈ J,
    ((Q.val.forcedSet true A (Z Q S) (W Q S)).card : ℝ)) / J.card
  let B := fun Q : Space P x y => ∑ i ∈ A, Q.val.missesOn (P.allNbr x y y) i
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (mean_linear_bound _ C B 1 0 ?_) ?_
  · intro Q
    rw [one_mul,add_zero]
    have eq (v) : Q.val.aug x y v = P.aug x y v := by
      funext t; simp [aug,Q.property.1]
    have eqd (v) : Q.val.deg x y v = P.deg x y v := by rw [deg,deg,eq]
    have eqn : Q.val.allNbr x y y = P.allNbr x y y := by simp only [allNbr,eq]
    have pt (S) (hs : S ∈ J) :
        ∑ z ∈ Z Q S, price β (D - P.deg x y z) ≤
        ((Q.val.forcedSet true A (Z Q S) (W Q S)).card : ℝ) + B Q := by
      have n : 0 < (labels S).card := by
        have he : S.card = A.card - 3 := (mem_powersetCard.mp hs).2
        rw [labels, card_image_of_injective _ Subtype.val_injective, he]
        exact Nat.sub_pos_of_lt ha
      simpa only [eqd,eqn] using (H Q S hs).fixed_mass n (price β) (price_le hi)
    have su := sum_le_sum pt
    rw [sum_add_distrib, sum_const,nsmul_eq_mul] at su
    have hn : (0 : ℝ) < J.card := res_pos A
    exact le_trans (div_le_div_of_nonneg_right su hn.le)
      (by rw [add_div,mul_div_cancel_left₀ _ hn.ne'])
  · rw [one_mul,add_zero]
    exact add_le_add le_rfl (forced_inside_mean h hd good)

/-- Unbounded deficiencies. q' = 1 - E|Z|/D since all failures are
included. Keeping |A| = D - d(x) + 1 even saves a term 1/D. -/
theorem price_unbounded (hd : P.deg x y x ≤ D) (ha : 2 < (P.missing x).card)
    (Z : Space P x y → Finset V) (W : Space P x y → V → Finset (Fin D))
    (H : ∀ Q : Space P x y, Fails Q.val x y η false (P.missing x) (P.missing x) (Z Q) (W Q))
    (sub : ∀ Q : Space P x y, Q.val.marks x y ⊆ Z Q) (lo : 0 ≤ β) (hi : β ≤ 1) :
    mean (fun Q : Space P x y => ∑ z ∈ Z Q, price β (D - P.deg x y z)) / D ≤
    mean (fun Q : Space P x y =>
      ((Q.val.forcedSet false (P.missing x) (Z Q) (W Q)).card : ℝ)) / D +
    β * ((P.deg x y x : ℝ)/D - (1 - mean (fun Q => ((Z Q).card : ℝ))/D)
        - mean (fun Q : Space P x y => ((Q.val.seen (Z Q) (W Q)).card : ℝ))/D) := by
  let Zc := fun Q : Space P x y => ((Z Q).card : ℝ)
  let B := fun Q : Space P x y => ((Q.val.seen (Z Q) (W Q)).card : ℝ)
  let F := fun Q : Space P x y =>
    ((Q.val.forcedSet false (P.missing x) (Z Q) (W Q)).card : ℝ)
  have hp : (0:ℝ) < D := by exact_mod_cast (Nat.zero_le _).trans_lt η.isLt
  have HH := mean_linear_bound
    (fun Q : Space P x y => ∑ z ∈ Z Q, price β (D - P.deg x y z)) F
    (fun Q => Zc Q - B Q) β (β*((P.deg x y x:ℝ)-D)) (by
      intro Q
      have eq (v) : Q.val.deg x y v = P.deg x y v := by
        unfold deg
        rw [show Q.val.aug x y v = P.aug x y v by funext t; simp [aug,Q.property.1]]
      have h' := (H Q).unbounded ((eq x).le.trans hd) (sub Q) ha lo hi
      simp only [eq,Nat.cast_add,Nat.cast_one,Nat.cast_sub hd] at h'
      unfold F Zc B
      refine h'.trans ?_
      dsimp only
      linarith only [lo])
  have em : mean (fun Q => Zc Q - B Q) = mean Zc - mean B := by
    rw [mean, sum_sub_distrib,sub_div];rfl
  rw [em] at HH
  refine (div_le_div_of_nonneg_right HH hp.le).trans ?_
  change _ ≤ mean F / D + β * ((P.deg x y x : ℝ)/D - (1 - mean Zc /D) - mean B /D)
  exact le_of_eq (by field_simp; ring)

end
end V6.Color
