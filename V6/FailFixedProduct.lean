import V6.FailFixed
import V6.Lemma63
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
open Batch Filter
set_option maxHeartbeats 3000000

open Joint

theorem envelope_mean {Ω : Type} [Fintype Ω] [Nonempty Ω] (a b ε : ℝ)
    (X q : Ω → ℝ) (bound : ∀ r, X r ≤ envelope a b (q r) + ε) :
    mean X ≤ envelope a b (mean q) + ε := by
  have p : (Fintype.card Ω:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have h := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun r _ => bound r)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card Ω))
  refine h.trans_eq ?_
  unfold envelope mean
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,
    sum_const,sum_const,sum_const,card_univ]
  simp only [nsmul_eq_mul]
  field_simp
  ring

def FixedProduct (D m : ℕ) (ε : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] {G : Graph V} {P : Color V D} {x y : V} {e : Fin D},
    G.Critical D → Frame G P x y → P.miss y e → G.p D x = m →
    Joint.Tp G D y ≤ Real.log D →
    let A := P.missing x
    let l := ⌊Real.log D⌋₊
    let inside := fun R : Reserves A => A \ R.val
    let M := ((m-2:ℕ):ℝ)
    ∃ n : Reserves A → ℕ,
      (∀ R, l/2 ≤ n R ∧ n R < l ∧ dropAt P x y e (inside R) l (n R)) ∧
      ∀ (α β : ℝ) (L : V → ℝ), 0 ≤ α → α ≤ 1/2 → 0 ≤ β → β ≤ 1 →
      (∀ t, 0 ≤ L t) → (∀ t, L t ≤ reference G D t) → (∀ t, L t ≤ α*D) →
      mean (fun R => walkPay G P x y e A (inside R) (n R) L (price β)) ≤
      envelope α (1/(M-1)) (mean (fun R => qRate P x y e A (inside R) (n R))) + ε

theorem fixed_product (m : ℕ) (hm : 13 ≤ m) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, FixedProduct D m ε := by
  filter_upwards [fixed_eventually (m+1) ep] with D base
  intro V inst G P x y e crit frame he hpx good A l inside M
  have k : A.card = m+1 := (Joint.start_card crit frame).trans (congrArg Nat.succ hpx)
  have mi (R : Reserves A) : (inside R).card = m-2 := by
    dsimp only [inside]
    rw [Nat.eq_sub_of_add_eq (card_sdiff_add_card_eq_card R.property.1),R.property.2,k]
    omega
  have rem (R : Reserves A) : (A \ inside R).card = 3 := by
    rw [Nat.eq_sub_of_add_eq (card_sdiff_add_card_eq_card (show inside R ⊆ A from sdiff_subset)),k,mi]
    omega
  have use (R : Reserves A) := base (I:=inside R) crit frame he k sdiff_subset (rem R)
    (by rw [mi]; omega) good
  letI := reserves_nonempty (show 3 ≤ A.card by omega)
  choose n hn using fun R => (use R).2.1
  refine ⟨n,hn,?_⟩
  intro α β L ha hu _ hb lp cap lb
  apply envelope_mean
  intro R
  have u := (use R).2.2 (n R) (hn R).2.2 α L (price β) ha hu lp cap lb (price_le hb)
  rwa [param,mi R] at u

end
end V6.FailWalk