import V6.InitialCover
namespace V6.DCount.Initial
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}
variable {l : V → ℝ} {B : ℝ}
open Row Row.Retain
variable {β : Fin D} {U : Finset (Fin D)}

theorem sum_special (R : Finset V) (C : V → Finset V) (S : Finset (V × V))
    (pos : ∀ t, 0 ≤ l t) :
    (∑ w ∈ R, ∑ t ∈ C w, if (w,t) ∈ S then l t else 0) ≤ ∑ p ∈ S, l p.2 := by
  have pos' (w t : V) : 0 ≤ if (w,t) ∈ S then l t else 0 := by
    split; exact pos _; exact le_rfl
  have eq : (∑ p : V × V, if p ∈ S then l p.2 else 0) = ∑ p ∈ S, l p.2 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [← eq, Fintype.sum_prod_type]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ R) (f :=
    fun w => ∑ t ∈ C w, if (w,t) ∈ S then l t else 0)
      (fun w _ _ => sum_nonneg (fun t _ => pos' w t))).trans
    (sum_le_sum fun w _ => sum_le_sum_of_subset_of_nonneg (subset_univ (C w)) (fun t _ _ => pos' w t))

set_option maxHeartbeats 800000
/-- The complete pointwise reduction to the remaining triples, before
taking any expectation or applying a loss estimate. -/
theorem raw (h : G.Critical D) (hd : 12 ≤ D) (f : Frame G P x y)
    (he : P.miss y e) (ea : P.edge y z a)
    (r : UniformWitness P x y a e F) (hj : j = 2 ∨ j = 1 ∧ P.miss x a)
    (hk : 13 ≤ (P.missing x).card)
    (pos : ∀ t, 0 ≤ l t) (ub : ∀ t, l t ≤ B)
    (cap : ∀ t, l t ≤ ((G.p D t - 11 : ℕ):ℝ)) :
    (∑ w ∈ G.N z, ∑ t ∈ G.N w, l t) ≤
    (triples P x y z F a e).card + ((D:ℝ) + 1 + (P.outside x e).card)*B +
      (G.deg x:ℝ)*l x + D * (G.p D z:ℝ) + (D:ℝ)*(F.card*B) +
      ((F \ P.missing z).card:ℝ) * (((D:ℝ)-12)^2/4) +
      2*((P.missing x).card:ℝ)*((G.deg x:ℝ)/D)*D/(((P.missing x).card:ℝ)-j-6) := by
  have cap' (t) : l t ≤ max ((G.p D t:ℝ)-11) 0 := by
    refine (cap _).trans ?_
    by_cases k : 11 ≤ G.p D t
    · rw [Nat.cast_sub k,Nat.cast_ofNat]; exact le_max_left _ _
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge k), Nat.cast_zero]
    exact le_max_right _ _
  let R := rows G P z F
  let C := fun w => cells G P x y z w a e F
  have pay := allow_sum h f he ea r B ((pos x).trans (ub x))
  have excl := exclusions h hd f pos ub cap' z a e F
  have cs := sum_le_sum (s := R) fun w hw => cover_row f he ea r hk hw pos ub cap
  simp only [sum_add_distrib] at cs
  have cnt := Nat.cast_le (α := ℝ) |>.mpr (recover (P := P) (x := x) (y := y)
    (z := z) (a := a) (e := e) (F := F) R C)
  simp only [Nat.cast_sum] at cnt
  have sp := (sum_special R C (specialEdges P x y z a e F) pos).trans
    (special_weight f he r hj hk z l cap)
  unfold remain at excl
  unfold R C at *
  linarith only [pay,excl,cs,cnt,sp]

end
end V6.DCount.Initial
