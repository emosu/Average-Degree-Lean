import V6.FailDrawHeight
import V6.FailUsableImage

/-! From restored draws to usable draws, losing only the blocked heavy triples. -/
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

def unpaid (P : Color V D) (x y : V) (e : Fin D) (l : ℕ)
    (R : Fin D → V → Finset (V × V)) (d : Fin D) (t : V) :=
  (R d t).filter fun p => ¬ Allowed P x y e l d t p

theorem unpaid_restore (P : Color V D) (x y : V) (e : Fin D) (l : ℕ) (wit : V → Finset (Fin D))
    (R : Fin D → V → Finset (V × V)) :
    restoreCount P x y e l wit R = restoreCount P x y e l wit (unpaid P x y e l R) := by
  unfold restoreCount
  refine sum_congr rfl fun d _ => sum_congr rfl fun t _ => Eq.symm (sum_subset (filter_subset _ _) ?_)
  intro p hp n
  have h := Classical.byContradiction fun neg => n (mem_filter.mpr ⟨hp,neg⟩)
  simp [restorePrice,h,avg]

def exceptional (P : Color V D) (x : V) (A : Finset (Fin D)) (m : ℕ)
    (β g d i j : Fin D) : Finset (V × V × V) :=
  let u := left A g d i
  let v := right A g d i j
  if u ≠ v then Restore.blockedWalks (imageRow P x β g d u v) x β u m else ∅

theorem exceptional_card (P : Color V D) (x : V) (A : Finset (Fin D)) (m : ℕ)
    (β g d i j : Fin D) :
    ((exceptional P x A m β g d i j).card:ℝ) = heightTip P x A m β g d i j := by
  unfold heightTip exceptional Restore.height
  dsimp only
  split <;> simp

theorem restore_exception (ha : A = P.missing x) (heavy : m ≤ (P.missing t).card)
    (wt : ∀ a, P.edge y p.1 a → P.witness x y p.1 a e false A A (l+1) (wit p.1))
    (d i j : Fin D) :
    restorePrice P x y e l wit d t p i j ≤ usablePrice P x y e l wit d t p i j +
      ∑ β ∈ Aᶜ, ∑ g, if (t,p.2,p.1) ∈ exceptional P x A m β g d i j then (1:ℝ) else 0 := by
  subst A
  have pn : 0 ≤ usablePrice P x y e l wit d t p i j := ite_nonneg zero_le_one le_rfl
  have nn : 0 ≤ ∑ β ∈ (P.missing x)ᶜ, ∑ g, if (t,p.2,p.1) ∈
      exceptional P x (P.missing x) m β g d i j then (1:ℝ) else 0 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  unfold restorePrice
  split
  · rename_i yes
    obtain ⟨_,a,β,g,yz,r⟩ := yes
    let u := left (P.missing x) g d i
    let v := right (P.missing x) g d i j
    by_cases us : Usable P x y p.1 p.2 t a e β g d u v (wit p.1) l
    · have up : usablePrice P x y e l wit d t p i j = 1 := if_pos ⟨a,β,g,yz,us⟩
      rw [up]
      exact le_add_of_nonneg_right nn
    have ex : ∃ (_ : β ∉ P.missing x), (Dispatch.post P x g d u v).link v β x p.1 ∧
        Restore.bad (imageRow P x β g d u v) x t β u := by
      by_contra n
      exact us ⟨r,fun bo hit bad => n ⟨bo,hit,bad⟩⟩
    obtain ⟨bo,hit,bad⟩ := ex
    obtain ⟨zw,wt',_⟩ := r.second yz (wt _ yz) bo hit
    have mem : (t,p.2,p.1) ∈ exceptional P x (P.missing x) m β g d i j := by
      simp only [exceptional,if_pos r.draw.distinct.symm]
      exact mem_filter.mpr ⟨mem_univ _,heavy.trans_eq (imageRow_card P x t β g d u v).symm,bad,
        (imageRow P x β g d u v).symm wt',(imageRow P x β g d u v).symm zw⟩
    refine le_add_of_nonneg_of_le pn ?_
    refine le_trans ?_ (single_le_sum (fun _ _ =>
      sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_compl.mpr bo))
    refine le_trans ?_ (single_le_sum (fun _ _ =>
      ite_nonneg zero_le_one le_rfl) (mem_univ g))
    rw [if_pos mem]
  exact add_nonneg pn nn

theorem count_limited (U : V → Finset (V × V)) (S : Finset (V × V × V)) :
    (∑ t, ∑ p ∈ U t, if (t,p.2,p.1) ∈ S then (1:ℝ) else 0) ≤ S.card := by
  simp only [sum_boole,← Nat.cast_sum,← card_sigma]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun q => (q.1,q.2.2,q.2.1)) ?_ ?_
  · exact fun _ h => (mem_filter.mp (mem_sigma.mp h).2).2
  rintro ⟨t,z,w⟩ _ ⟨t',z',w'⟩ _ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  rfl

end
end V6.FailDraw
