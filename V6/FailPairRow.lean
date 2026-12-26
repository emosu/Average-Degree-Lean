import V6.FailPairRowMean

/-! Sum A₂ over both prescribed outside labels, the color of the first
edge, and the fixed-blank space. -/
namespace V6.FailWalk
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t u : V}
    {d i η : Fin D} {A I : Finset (Fin D)}
    {Z S : Finset V} {W : V → Finset (Fin D)}
    {G : Graph V} {R : Fin D → V → Finset (V × V)} {r b ω : ℝ}
open Row DCount
variable {z w : V} {β g j : Fin D} {p : V × V}
open Loss
variable {F : Space P x y → Fin D → V → Finset (V × V)}

theorem linked_budget (hm : 2 ≤ I.card) (a : I → Option V) :
    0 ≤ 1 - pairMean (linked a) := by
  have h₂ : 2 ≤ Fintype.card I := by rwa [Fintype.card_coe]
  apply sub_nonneg.mpr
  refine le_trans (pairMean_mono h₂ ?_) (pairMean_unif h₂ 1).le
  intro i j _
  cases h : a i with
  | none => rw [linked_none _ h]; exact zero_le_one
  | some t => rw [linked_some _ h]; split <;> norm_num

theorem full_budget (hm : 2 ≤ I.card) (P : Color V D) (x : V) (A : Finset (Fin D)) :
    0 ≤ (D:ℝ) - C (restrictedRecord P x A I) := by
  have s := sum_nonneg (s:=univ) fun c _ => linked_budget hm (restrictedRecord P x A I c)
  rwa [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← C_sum] at s

theorem extend_cost (A : Finset (Fin D)) {k : ℝ} {f : Fin D → ℝ}
    (hk : 0 ≤ k) (h : ∀ d ∈ A, f d ≤ k) : ∑ d ∈ A, f d ≤ (D:ℝ)*k := by
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_univ _).trans (Fintype.card_fin D).le)) hk

theorem sum_palette (hm : 2 ≤ I.card) (P : Color V D) (x : V)
    (A : Finset (Fin D)) {h e : ℝ} (hp : 0 ≤ h) (ep : 0 ≤ e) :
    (∑ c ∈ Aᶜ, (h*(1-pairMean (linked (restrictedRecord P x A I c)))+e)) ≤
      h*((D:ℝ)-C (restrictedRecord P x A I))+(D:ℝ)*e := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ =>
    add_nonneg (mul_nonneg hp (linked_budget hm (restrictedRecord P x A I c))) ep)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,mul_one,C_sum]

theorem row_cost_total (blank : P.Blank x y) (ha : A = P.missing x)
    (sub : I ⊆ A) (hm : 2 ≤ I.card)
    (F : Space P x y → Fin D → V → Finset (V × V)) :
    (∑ Q, testSum A (F Q) (rowCost Q.val x A I)) ≤
      (D:ℝ)*((D:ℝ)*∑ Q : Space P x y, ((D:ℝ)-C (restrictedRecord Q.val x A I))) := by
  simp_rw [rowRun_eq]
  have pos := sum_nonneg (s:=univ) fun (Q : Space P x y) _ => full_budget hm Q.val x A
  rw [sum_comm]
  refine extend_cost _ (mul_nonneg (Nat.cast_nonneg _) pos) fun d _ => ?_
  rw [sum_comm]
  refine extend_cost _ pos fun g hg => ?_
  rw [sum_comm]
  refine (sum_le_sum fun β hb => rowRun_total blank ha sub hm hg hb d F).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun Q _ => ?_
  simpa only [one_mul,add_zero,mul_zero] using
    sum_palette hm Q.val x A zero_le_one (le_rfl : (0:ℝ) ≤ 0)

theorem row_mean (blank : P.Blank x y) (ha : A = P.missing x)
    (sub : I ⊆ A) (hm : 2 ≤ I.card)
    (F : Space P x y → Fin D → V → Finset (V × V)) :
    mean (fun Q => testSum A (F Q) (rowCost Q.val x A I)/(D:ℝ)^3) ≤
      mean (fun Q : Space P x y => 1-C (restrictedRecord Q.val x A I)/(D:ℝ)) := by
  have hD : 2 ≤ D := hm.trans ((card_le_univ I).trans (Fintype.card_fin D).le)
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold mean
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← sum_div,div_le_iff₀ (pow_pos dp 3)]
  refine (row_cost_total blank ha sub hm F).trans_eq ?_
  rw [mul_sum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro Q _
  field_simp
  ring

end
end V6.FailWalk
