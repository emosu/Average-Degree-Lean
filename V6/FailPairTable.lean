import V6.FailPairTableMean

/-! The second loss term A₁ at a fixed deficiency. The exceptional
allowance uses exactly the same penultimate set as the pair credit. -/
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

variable {n : ℕ}

theorem table_cost_total (blank : P.Blank x y) (ha : A = P.missing x)
    (sub : I ⊆ A) (hm : 11 ≤ I.card)
    (F : Space P x y → Fin D → V → Finset (V × V))
    (pr : ∀ Q, Prefix Q.val x y η A I n (F Q)) :
    (∑ Q, testSum A (F Q) (tableCost Q.val x A I)) ≤
      (D:ℝ)*∑ Q : Space P x y, (prev Q.val x y η A I n *
        ((D:ℝ)-C (restrictedRecord Q.val x A I)) +
        (D:ℝ)*(2*(penultimate Q.val x A I).card/(I.card:ℝ))) := by
  have h₂ : 2 ≤ I.card := by omega
  simp_rw [tableRun_eq]
  have nonneg (Q : Space P x y) : 0 ≤ prev Q.val x y η A I n := Nat.cast_nonneg _
  rw [sum_comm]
  refine extend_cost _ (sum_nonneg fun Q _ =>
    add_nonneg (mul_nonneg (nonneg Q) (full_budget h₂ Q.val x A)) (by positivity)) ?_
  intro d hd
  rw [sum_comm]
  refine (sum_le_sum fun g hg => tableRun_total blank ha sub hm hd hg F pr).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun Q _ => sum_palette h₂ Q.val x A (nonneg Q) (by positivity)

theorem table_mean (blank : P.Blank x y) (ha : A = P.missing x)
    (sub : I ⊆ A) (hm : 11 ≤ I.card)
    (F : Space P x y → Fin D → V → Finset (V × V))
    (pr : ∀ Q, Prefix Q.val x y η A I n (F Q)) :
    mean (fun Q => testSum A (F Q) (tableCost Q.val x A I)/(D:ℝ)^3) ≤
      mean (fun Q : Space P x y =>
        prev Q.val x y η A I n / D * (1 - C (restrictedRecord Q.val x A I)/D) +
        2*((penultimate Q.val x A I).card/(D:ℝ))/I.card) := by
  have hD : 11 ≤ D := hm.trans ((card_le_univ I).trans (Fintype.card_fin D).le)
  have dp : 0 < (D:ℝ) := Nat.cast_pos.mpr (by omega)
  have ip : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold mean
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← sum_div,div_le_iff₀ (pow_pos dp 3)]
  refine (table_cost_total blank ha sub hm F pr).trans_eq ?_
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro Q _
  field_simp
  ring

end
end V6.FailWalk
