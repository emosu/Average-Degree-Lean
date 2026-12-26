import V6.InitialNumericGraph

/-! Taking expectations without independence assumptions. The mean size of
the failure set and of its unmarked part are both determined by the same
destination rate. -/
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type} [Fintype V] {D j : ℕ} {G : Graph V} {P : Color V D}
  {x y z : V} {e : Fin D} {F : Finset (Fin D)} {α β : ℝ}

open Loss
section
variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {R T L S : Ω → ℝ}

private theorem mean_fail_identity {d k D : ℝ} (dp : 0 < D) (ks : k+d=D+1)
    (nT nL nS a b c : ℝ) :
    1/D * (nT / D^2 + (D-nL)*a + (d-2)/D + b*(D-k-nL) + c*nS) =
      nT / D^3 + a*(1 - 1/D*nL) + (d/D - 2*(1/D))*(1/D) +
      b*(d/D - 1/D*nL - 1/D) + c*nS/D := by
  rw [show k = D+1-d by linarith]
  field_simp
  ring

theorem mean_fail {d k D a b c : ℝ} (dp : 0 < D) (ks : k+d=D+1)
    (cost : ∀ Q, R Q ≤ T Q / D^2 + (D-L Q)*a + (d-2)/D + b*(D-k-L Q) + c*S Q) :
    1/D * mean R ≤
      mean T / D^3 + a*(1 - 1/D*mean L) + (d/D - 2*(1/D))*(1/D) +
      b*(d/D - 1/D*mean L - 1/D) + c*mean S/D := by
  rw [← mean_fail_identity dp ks]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have bound := sum_le_sum (s := univ) fun Q _ => cost Q
  simp only [sum_add_distrib,← sum_div,← sum_mul,← mul_sum,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul] at bound
  have hn : (0:ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  unfold mean
  rw [div_le_iff₀ hn]
  refine bound.trans (le_of_eq ?_)
  field_simp
  ring

theorem mean_marks {d k D a : ℝ} (dp : 0 < D) (kp : 0 < k)
    (cost : ∀ Q, R Q ≤ T Q / D^2 + k*a + (d-2)/D + S Q/4) :
    mean R/k ≤ mean T/(k*D^2) + a +
      (d/D - 2*(1/D))*(1/D)/(k/D) + mean S/(4*k) := by
  have bound := sum_le_sum (s := univ) fun Q _ => cost Q
  simp only [sum_add_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul] at bound
  have hn : (0:ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  unfold mean
  rw [div_le_iff₀ kp,div_le_iff₀ hn]
  refine bound.trans (le_of_eq ?_)
  field_simp
  ring

end

theorem choose_family (P : Color V D) (x y : V) (e : Fin D) :
    ∃ W : Space P x y → V → Finset (Fin D), ∀ Q, ∀ z ∈ Z Q.val x y e,
      FailsAt Q.val x y e z (W Q z) := by
  exact ⟨fun Q => (choose_W Q.val x y e).choose,fun Q => (choose_W Q.val x y e).choose_spec⟩

theorem size_scaled (h : G.Critical D) (f : Frame G P x y) (he : P.miss y e) :
    ((P.missing x).card:ℝ) + G.deg x = (D:ℝ)+1 ∧
    ((P.outside x e).card:ℝ) = (G.deg x:ℝ)-2 := by
  obtain ⟨ks,d2,o⟩ := base_sizes h f he
  exact ⟨by exact_mod_cast ks,by rw [o,Nat.cast_sub d2,Nat.cast_ofNat]⟩

theorem Z_scaled (h : P.Blank x y) (e : Fin D) :
    ((Z P x y e).card:ℝ) = (D:ℝ) - (longV P x y e).card ∧
    ((Z P x y e \ P.marks x y).card:ℝ) =
      (D:ℝ) - (P.missing x).card - (longV P x y e).card := by
  obtain ⟨a,b⟩ := Z_size_eq h e
  have b' : ((Z P x y e \ P.marks x y).card:ℝ) + (P.missing x).card + (longV P x y e).card = D :=
    by exact_mod_cast b
  exact ⟨eq_sub_of_add_eq (by exact_mod_cast a),by linarith⟩

end
end V6.DCount.Initial
