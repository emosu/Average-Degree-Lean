import V6.FailOmitPreCover

/-! Raw pointwise bound for the walks through arbitrary failures, with
the witness, reserve and adaptive omissions charged separately. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)}
open FailSelect Row Row.Retain DCount.Initial
variable {z : V} {a e β g : Fin D} {l : ℕ} {fixed : Bool} {L : V → ℝ} {α : ℝ}
  {R F : Finset (Fin D)} {S : Finset V} {W : V → Finset (Fin D)} {A : V → Fin D}

theorem return_x (G : Graph V) (x z : V) (lp : ∀ t, 0 ≤ L t) :
    (∑ w ∈ G.N z, if x ∈ G.N w then L x else 0) ≤ (G.deg x:ℝ)*L x := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (lp x)
  apply Nat.cast_le.mpr
  exact card_le_card fun w hw => mem_N.mpr (G.symm (mem_N.mp (mem_filter.mp hw).2))

theorem one_failure (h : G.Critical D) (f : Frame G P x y) (yz : P.edge y z a)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ G.p D t)
    (e : Fin D) (fixed : Bool) (R F : Finset (Fin D)) :
    (∑ w ∈ G.N z, ∑ t ∈ G.N w, L t) ≤
      (∑ w ∈ G.N z, ∑ t ∈ live G P x y z w a e fixed R F, L t) +
      removed G P z F L + ((G.deg x:ℝ)*L x + D) + (D:ℝ)*G.p D z +
      removed G P z (P.missing x \ R) L +
      ∑ w ∈ G.N z, ∑ t ∈ G.N w,
        if ∃ g ∈ excluded P x a e fixed F, P.edge w t g then (G.p D t:ℝ) else 0 := by
  have pre := sum_le_sum fun w hw => split_row f yz lp cap hw e fixed R F
  simp only [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul] at pre
  rw [← add_assoc _ ((G.deg x:ℝ)*L x) (D:ℝ)]
  refine pre.trans (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (return_x G x z lp)) ?_)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.cap z)) (Nat.cast_nonneg _))) le_rfl) le_rfl)
  split
  · exact le_rfl
  · exact Nat.cast_nonneg _

theorem preliminary (h : G.Critical D) (f : Frame G P x y)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ G.p D t)
    (lb : fixed = true → α ≤ 1/2 → ∀ t, L t ≤ α*D)
    (edges : ∀ z ∈ S, P.edge y z (A z)) (sz : ∀ z ∈ S, (W z).card ≤ 1)
    (e : Fin D) (R : Finset (Fin D)) :
    (∑ z ∈ S, ∑ w ∈ G.N z, ∑ t ∈ G.N w, L t) ≤
      surviving G P x y S A e fixed R W L +
      coeff fixed α * (D:ℝ)^2 * (P.seen S W).card +
      ((G.deg x:ℝ)*L x + D)*S.card + D*(∑ z ∈ S, (G.p D z:ℝ)) +
      reservedSet G P L S (P.missing x \ R) +
      charge G P S (fun z => excluded P x (A z) e fixed (W z)) := by
  have pre := sum_le_sum fun z hz =>
    one_failure h f (edges z hz) lp cap e fixed R (W z)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at pre
  rw [← mul_sum,← mul_add (S.card:ℝ),mul_comm (S.card:ℝ)] at pre
  exact pre.trans (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (witness_rows h lp cap lb P sz)) le_rfl) le_rfl) le_rfl) le_rfl)

theorem preliminary_normalized (h : G.Critical D) (f : Frame G P x y)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ G.p D t)
    (lb : fixed = true → α ≤ 1/2 → ∀ t, L t ≤ α*D)
    (edges : ∀ z ∈ S, P.edge y z (A z)) (sz : ∀ z ∈ S, (W z).card ≤ 1)
    (e : Fin D) (R : Finset (Fin D)) :
    (∑ z ∈ S, DCount.T2 G D L z)/(D:ℝ) ≤
      surviving G P x y S A e fixed R W L/(D:ℝ)^3 +
      coeff fixed α * ((P.seen S W).card/(D:ℝ)) +
      (G.deg x/(D:ℝ))*(L x/D)*(S.card/(D:ℝ)) + S.card/(D:ℝ)^2 +
      (∑ z ∈ S, (G.p D z:ℝ))/(D:ℝ)^2 +
      reservedSet G P L S (P.missing x \ R)/(D:ℝ)^3 +
      charge G P S (fun z => excluded P x (A z) e fixed (W z))/(D:ℝ)^3 := by
  have dp : (0:ℝ) < D := by exact_mod_cast (h.deg_pos x).trans_le (h.cap x)
  unfold DCount.T2
  rw [← sum_div]
  have b := div_le_div_of_nonneg_right (preliminary h f lp cap lb edges sz e R)
    (pow_nonneg dp.le 3)
  refine le_trans (le_of_eq ?_) (b.trans_eq ?_)
  · field_simp
    exact Or.inl (pow_succ _ _)
  · field_simp
    ring

end
end V6.FailOmit
