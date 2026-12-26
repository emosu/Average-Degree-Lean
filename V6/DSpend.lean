import V6.DTestSum
import V6.DOutFee
import V6.DOCount
import V6.EPSum
import V6.LowSquareBase

/-! Expected costs through a family of destinations. The family is
allowed to depend on the coloring, including the exceptional pairs. -/
namespace V6.DCount
open Color Graph Graph.Chain Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P Q : Color V D}
  {x y z w t v : V} {e a b c d g i m : Fin D} {K H F : Finset (Fin D)} {j : ℕ}

variable {k : ℕ}

theorem space_A (Q : Space P x y) : Q.val.missing x = P.missing x := by
  ext i; simp only [mem_missing,Q.property.2.1]

theorem space_O (Q : Space P x y) (e : Fin D) : Q.val.outside x e = P.outside x e := by
  ext i; simp only [outside,mem_filter,Q.property.2.1]

theorem all_mixed (h : P.Blank x y) (e : Fin D) (j : ℕ) :
    ∑ Q : Space P x y, mixedFee Q.val x y e j ≤
    ∑ Q : Space P x y, ∑ c ∈ P.outside x e,
      EP.mixed (P.missing x).card j (N Q.val x c) := by
  simp only [mixedFee,space_A,space_O]
  rw [sum_comm, sum_comm (s := (univ : Finset (Space P x y))) (t := P.outside x e)
    (f := fun Q c => EP.mixed (P.missing x).card j (N Q.val x c))]
  exact sum_le_sum fun c hc => mixed_bound h
    (fun m => (mem_filter.mp hc).2.1 (mem_missing.mp m)) j

def through (G : Graph V) (b : V → ℝ) (W : Finset V) :=
  ∑ v ∈ W, ∑ t ∈ G.N v, b t

def rawSum (P : Color V D) (x y : V) (e : Fin D) (j : ℕ) (W : Space P x y → Finset V) :=
  ∑ Q : Space P x y, ∑ c ∈ P.outside x e,
    EP.raw (P.missing x).card j (P.outside x e).card (W Q).card (N Q.val x c)

theorem all_outer (h : P.Blank x y) (he : P.miss y e)
    (j l d : ℕ) (W : Space P x y → Finset V)
    (bad : ∀ Q : Space P x y, (l=8 ∧ d=0 ∧ j=8) ∨
      (l=0 ∧ j=1 ∧ ∀ v ∈ W Q, (except3 Q.val x y v e).card ≤ d)) :
    ((P.missing x).card-l)*(∑ Q : Space P x y, ∑ v ∈ W Q, (outer Q.val x y v e j).card) ≤
    rawSum P x y e j W + ∑ Q, (W Q).card * d := by
  have step := sum_le_sum (s := univ) fun Q _ => outer_fee Q.val x y e j l d (W Q) (bad Q)
  simp only [space_A,space_O,← mul_sum,sum_add_distrib] at step
  exact step.trans (Nat.add_le_add_right (count_outside h he j W) _)

set_option maxHeartbeats 2000000

theorem spend (crit : G.Critical D) (f : Frame G P x y) (he : P.miss y e)
    (b : V → ℝ) (M : ℝ) (pos : ∀ t, 0 ≤ b t) (ub : ∀ t, b t ≤ M)
    (cost : ∀ t, b t ≤ ((G.p D t - 2 : ℕ) : ℝ))
    (W : Space P x y → Finset V) (j l d : ℕ)
    (adj : ∀ Q : Space P x y, ∀ v ∈ W Q, Q.val.adj x v)
    (except : ∀ Q : Space P x y, ∀ v ∈ W Q, (except2 Q.val x y v e j).card ≤ 2)
    (bad : ∀ Q : Space P x y, (l=8 ∧ d=0 ∧ j=8) ∨
      (l=0 ∧ j=1 ∧ ∀ v ∈ W Q, (except3 Q.val x y v e).card ≤ d))
    (hk : l < (P.missing x).card)
    (B : ℕ)
    (mc : (∑ Q : Space P x y, ∑ c ∈ P.outside x e,
      EP.mixed (P.missing x).card j (N Q.val x c)) ≤ Fintype.card (Space P x y)*B)
    (Y : Space P x y → ℝ)
    (rc : (rawSum P x y e j W : ℝ) / ((P.missing x).card - (l:ℝ)) ≤ ∑ Q, Y Q) :
    ∑ Q, through G b (W Q) ≤
    ∑ Q, ((W Q).card * (2 + b x + M + d / ((P.missing x).card - (l:ℝ))) +
      (B:ℝ) + Y Q) := by
  let m := ((P.missing x).card:ℝ) - l
  have mp : 0 < m := sub_pos.mpr (by exact_mod_cast hk)
  have raw := Nat.cast_le (α := ℝ) |>.mpr (all_outer f.B he j l d W bad)
  rw [Nat.cast_mul,Nat.cast_sub hk.le,Nat.cast_add] at raw
  have out : ((∑ Q : Space P x y, ∑ v ∈ W Q, (outer Q.val x y v e j).card : ℕ):ℝ) ≤
      (∑ Q, Y Q) + (∑ Q, ((W Q).card:ℝ)*d)/m := by
    refine le_trans ((le_div_iff₀' mp).mpr raw) ?_
    rw [add_div]
    exact add_le_add rc (by simp only [Nat.cast_sum,Nat.cast_mul,le_refl])
  have mix := Nat.cast_le (α := ℝ) |>.mpr ((all_mixed f.B e j).trans mc)
  rw [Nat.cast_mul] at mix
  have w := sum_le_sum (s := (univ : Finset (Space P x y))) fun Q _ =>
    weight_sum crit (LowSquare.sample f Q) (W Q) (adj Q) (except Q) b M pos ub cost
  rw [sum_add_distrib,sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum] at w
  refine w.trans ((add_le_add (add_le_add le_rfl mix) out).trans ?_)
  unfold m
  simp only [mul_add,← mul_div_assoc,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_div]
  exact le_of_eq (by ring)

end
end V6.DCount
