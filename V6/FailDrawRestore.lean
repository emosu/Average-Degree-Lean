import V6.FailDrawException
import V6.FailDrawBind

/-! The bad restoration alternatives are negligible on average. -/
namespace V6.FailDraw
open Color Row FailSelect Finset DCount Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d i j : Fin D} {A I O T W : Finset (Fin D)} {X : Finset V}
  {R : Fin D → V → Finset (V × V)} {p : V × V}
variable [Fintype V] {wit : V → Finset (Fin D)}

variable {m : ℕ}

def exceptions (P : Color V D) (x : V) (A : Finset (Fin D)) (m : ℕ)
    (d : Fin D) (t : V) (p : V × V) (i j : Fin D) : ℝ :=
  ∑ β ∈ Aᶜ, ∑ g, if (t,p.2,p.1) ∈ exceptional P x A m β g d i j then (1:ℝ) else 0

theorem exceptions_total (P : Color V D) (x : V) (hk : 2 ≤ A.card) (m : ℕ)
    (R : Fin D → V → Finset (V × V)) :
    rawBill A R 0 (exceptions P x A m) ≤ heightCost P x A m := by
  let U := Aᶜ ×ˢ (univ : Finset (Fin D))
  let F (d : Fin D) (c : Fin D × Fin D) (t : V) (p : V × V) (i j : Fin D) :=
    if (t,p.2,p.1) ∈ exceptional P x A m c.1 c.2 d i j then (1:ℝ) else 0
  let C (d : Fin D) (c : Fin D × Fin D) := heightTip P x A m c.1 c.2 d
  let E (_ : Fin D) (_ : Fin D × Fin D) (_ _ : Fin D) := (0:ℝ)
  refine (bind hk R 0 U F C E (fun d t p i j => by
    rw [show U = Aᶜ ×ˢ univ from rfl,sum_product]; rfl) ?_).trans_eq ?_
  · intro d c _ i _ j _
    simp only [E,add_zero,ite_self,one_mul,C]
    rw [← exceptional_card]
    exact count_limited (R d) _
  simp only [U,sum_product,C,E,avg,sum_const_zero,zero_div,add_zero,heightCost]
  exact sum_comm

theorem restore_bound (ha : A = P.missing x) (hk : 2 ≤ A.card)
    (heavy : ∀ d t, ∀ p ∈ R d t, Allowed P x y e l d t p ∨ m ≤ (P.missing t).card)
    (wt : ∀ d t, ∀ p ∈ R d t, ∀ a, P.edge y p.1 a →
      P.witness x y p.1 a e false A A (l+1) (wit p.1)) :
    restoreCount P x y e l wit R ≤ usableCount P x y e l wit (unpaid P x y e l R) +
      heightCost P x A m := by
  rw [unpaid_restore]
  refine le_trans ?_ (add_le_add le_rfl (exceptions_total P x hk m (unpaid P x y e l R)))
  unfold restoreCount usableCount rawBill
  rw [← ha]
  simp only [add_zero,ite_self,one_mul,← sum_add_distrib]
  refine sum_le_sum fun d _ => sum_le_sum fun t _ => sum_le_sum fun p hp => ?_
  rw [← avg_add]
  obtain ⟨hm,no⟩ := mem_filter.mp hp
  exact avg_mono hk fun i _ j _ =>
    restore_exception ha ((heavy d t p hm).resolve_left no) (wt d t p hm) d i j

variable {ε : ℝ}
theorem mean_restore_bound (blank : P.Blank x y) (ha : A = P.missing x) (kh : 200 ≤ A.card)
    (ep : 0 < ε) (big : 200 ≤ ε*D)
    (wit : Space P x y → V → Finset (Fin D))
    (F : Space P x y → Fin D → V → Finset (V × V))
    (heavy : ∀ Q : Space P x y, ∀ d t, ∀ p ∈ F Q d t, Allowed Q.val x y e l d t p ∨
      ⌈ε*D⌉₊ ≤ (Q.val.missing t).card)
    (wt : ∀ Q : Space P x y, ∀ d t, ∀ p ∈ F Q d t, ∀ a, Q.val.edge y p.1 a →
      Q.val.witness x y p.1 a e false A A (l+1) (wit Q p.1)) :
    mean (fun Q : Space P x y => restoreCount Q.val x y e l (wit Q) (F Q))/(D:ℝ)^3 ≤
    mean (fun Q : Space P x y => usableCount Q.val x y e l (wit Q)
      (unpaid Q.val x y e l (F Q)))/(D:ℝ)^3 + 800/ε/A.card := by
  have hp := (card_le_univ A).trans (Fintype.card_fin _).le
  have dp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have u := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun Q _ =>
    restore_bound (ha.trans (space_A Q).symm) (by omega) (heavy Q) (wt Q))
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Space P x y)))
  rw [sum_add_distrib,add_div] at u
  refine (div_le_div_of_nonneg_right (u.trans (add_le_add le_rfl
    (mean_height blank ha kh ep big))) (pow_pos dp 3).le).trans_eq ?_
  rw [add_div,mul_div_cancel_left₀ _ (pow_pos dp 3).ne']
  rfl

end
end V6.FailDraw
