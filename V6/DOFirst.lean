import V6.DMixFee
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! First losses for ordered outside pairs. For fixed δ and i, the
protected endpoint determines the terminal. Each γ and each destination
can then occur at most once. -/
namespace V6.DCount.Outside
open Color Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D}
    {x y v t : V} {g d e i : Fin D} {j : ℕ} {W : Finset V}

def hit (P : Color V D) (x v : V) (g d i : Fin D) :=
  ∃ t, P.edge v t g ∧ P.record x i d = some t

def first (P : Color V D) (x y : V) (j : ℕ) (W : Finset V) (g d i : Fin D) :=
  (triples P x y j W g d i).filter fun v => hit P x v g d i

def rest (P : Color V D) (x y : V) (j : ℕ) (W : Finset V) (g d i : Fin D) :=
  (triples P x y j W g d i).filter fun v => ¬hit P x v g d i

omit [Fintype V] in
theorem split_triples (P : Color V D) (x y : V) (j : ℕ) (W : Finset V)
    (g d i : Fin D) :
    (triples P x y j W g d i).card = (first P x y j W g d i).card +
      (rest P x y j W g d i).card :=
  (filter_card_add_filter_neg_card_eq_card _).symm

omit [Fintype V] in
theorem first_fixed (P : Color V D) (x y : V) (j : ℕ) (W : Finset V)
    (O : Finset (Fin D)) (hd : d ∈ O) (i : Fin D) :
    ∑ g ∈ O.erase d, (first P x y j W g d i).card ≤
      min W.card (O.card-1) * (1-residual P x d i) := by
  let S : Finset (Σ _ : Fin D, V) :=
    (O.erase d).sigma fun g => first P x y j W g d i
  have data (a : Σ _ : Fin D, V) (ha : a ∈ S) :
      a.1 ∈ O.erase d ∧ a.2 ∈ W ∧ hit P x a.2 a.1 d i := by
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp ha
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₂
    exact ⟨h₁,(mem_filter.mp h₃).1,h₄⟩
  rw [← card_sigma]
  change S.card ≤ _
  cases hr : P.record x i d with
  | none =>
    have emp : S = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro a ha
      obtain ⟨_,_,t,_,ht⟩ := data a ha
      rw [hr] at ht
      contradiction
    simp [emp]
  | some t =>
    have edge (a : Σ _ : Fin D, V) (ha : a ∈ S) : P.edge a.2 t a.1 := by
      obtain ⟨_,_,z,ez,hz⟩ := data a ha
      exact Option.some.inj (hz.symm.trans hr) ▸ ez
    have dest : S.card ≤ W.card := by
      apply card_le_card_of_injOn (fun a => a.2) (fun a ha => (data a ha).2.1)
      rintro ⟨g,v⟩ ha ⟨k,w⟩ hb eq
      change v = w at eq
      subst w
      have e : g = k := P.uniq (edge _ ha) (edge _ hb)
      rw [e]
    have lab : S.card ≤ (O.erase d).card := by
      apply card_le_card_of_injOn (fun a => a.1) (fun a ha => (data a ha).1)
      rintro ⟨g,v⟩ ha ⟨k,w⟩ hb eq
      change g = k at eq
      subst k
      have e : v = w := P.det (P.symm (edge _ ha)) (P.symm (edge _ hb))
      rw [e]
    rw [card_erase_of_mem hd] at lab
    simpa only [residual,hr,reduceCtorEq,if_false,Nat.sub_zero,mul_one] using le_min dest lab

theorem first_total (P : Color V D) (x y : V) (j : ℕ) (W : Finset V)
    (O : Finset (Fin D)) (hd : d ∈ O) :
    (∑ g ∈ O.erase d, ∑ i ∈ P.missing x, (first P x y j W g d i).card) ≤
      min W.card (O.card-1) * ∑ t, N P x d t := by
  rw [sum_comm]
  have a := sum_le_sum (s := P.missing x)
    fun i _ => first_fixed P x y j W O hd i
  rw [← mul_sum] at a
  have eq : ∑ i ∈ P.missing x, (1-residual P x d i) = ∑ t, N P x d t := by
    refine add_left_cancel (a := ∑ i ∈ P.missing x, residual P x d i) ?_
    rw [residual_eq,← sum_add_distrib]
    simp_rw [fun i => Nat.add_sub_of_le (show residual P x d i ≤ 1 by unfold residual; split <;> omega)]
    simp
  rwa [eq] at a

theorem reverse_order (O : Finset (Fin D)) (f : Fin D → Fin D → ℕ) :
    (∑ g ∈ O, ∑ d ∈ O.erase g, f g d) = ∑ d ∈ O, ∑ g ∈ O.erase d, f g d := by
  have eq (g : Fin D) : O.erase g = O.filter (fun d => d ≠ g) := by
    ext d
    simp [and_comm]
  simp_rw [eq,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun d _ => sum_congr rfl fun g _ => if_congr ne_comm rfl rfl)

end
end V6.DCount.Outside
