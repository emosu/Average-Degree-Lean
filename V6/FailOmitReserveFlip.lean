import V6.FailOmitWalk

/-! For a reserved row color i, flip at a terminal missing i. The recovered
color of the first edge and the new i-edge determine the preimage triple. -/
namespace V6.FailOmit
open Color Graph Graph.Chain Finset Loss Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {G : Graph V}
  {x y u v t w : V} {i j c : Fin D} {E : Finset (V × V)} {e : ℝ}
variable {r K : ℝ} {L : V → ℝ} {S : Space P x y → Finset V}

def triple (P : Color V D) (E : Finset (V × V)) (i j : Fin D) (t : V) : ℝ :=
  ∑ p ∈ E, if P.edge p.1 p.2 i ∧ P.edge p.2 t j ∧ P.miss t i then (1:ℝ) else 0

omit [Fintype V] in
theorem triple_pos (P : Color V D) (E : Finset (V × V)) (i j : Fin D) (t : V) :
    0 ≤ triple P E i j t :=
  sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

omit [Fintype V] in
theorem triple_le_one (P : Color V D) (E : Finset (V × V)) (i j : Fin D) (t : V) :
    triple P E i j t ≤ 1 := by
  unfold triple
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have unique : (E.filter (fun p => P.edge p.1 p.2 i ∧ P.edge p.2 t j ∧ P.miss t i)).card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨u,w⟩ a ⟨u',w'⟩ b
    obtain ⟨_,uw,wt,_⟩ := mem_filter.mp a
    obtain ⟨_,uw',wt',_⟩ := mem_filter.mp b
    have eq : w = w' := P.det (P.symm wt) (P.symm wt')
    subst w'
    exact Prod.ext (P.det (P.symm uw) (P.symm uw')) rfl
  exact_mod_cast unique

omit [Fintype V] in
theorem triple_flip (Q : Space P x y) (E : Finset (V × V)) (i j : Fin D) (t : V) :
    triple Q.val E i j t ≤ triple (flipAt i j t Q).val E j i t +
      if i ≠ j ∧ Q.val.miss t i ∧ Q.val.touches x y i j t then 1 else 0 := by
  split
  · exact (triple_le_one Q.val E i j t).trans (le_add_of_nonneg_left (triple_pos _ _ _ _ _))
  · next no =>
      rw [add_zero]
      unfold triple
      refine sum_le_sum fun p _ => ?_
      split
      · next m =>
          obtain ⟨uw,wt,mt⟩ := m
          have ne : i ≠ j := by
            rintro rfl
            exact mt ⟨_,Q.val.symm wt⟩
          have ok : ¬ Q.val.touches x y i j t := fun h => no ⟨ne,mt,h⟩
          have tw : Q.val.link i j t p.2 := .single (.inr (Q.val.symm wt))
          have tu : Q.val.link i j t p.1 := tw.tail (.inl (Q.val.symm uw))
          rw [if_pos]
          refine ⟨?_,?_,flip_miss Q ok mt⟩
          · rwa [flip_val,if_neg ok,change_edge,if_pos tu,Equiv.swap_apply_right]
          · rwa [flip_val,if_neg ok,change_edge,if_pos tw,Equiv.swap_apply_left]
      · exact ite_nonneg zero_le_one le_rfl

theorem triple_inverse (P : Color V D) (E : Finset (V × V)) (i : Fin D) :
    (∑ j, ∑ t, triple P E j i t) ≤ E.card := by
  unfold triple
  rw [← Fintype.sum_prod_type'
    (fun j t => ∑ p ∈ E, if P.edge p.1 p.2 j ∧ P.edge p.2 t i ∧ P.miss t j then (1:ℝ) else 0)]
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ E, (1:ℝ)) ?_ (by simp)
  apply sum_le_sum
  intro p _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have unique : (univ.filter (fun a : Fin D × V =>
      P.edge p.1 p.2 a.1 ∧ P.edge p.2 a.2 i ∧ P.miss a.2 a.1)).card ≤ 1 :=
    card_le_one.mpr fun _ a _ b => Prod.ext
      (P.uniq (mem_filter.mp a).2.1 (mem_filter.mp b).2.1)
      (P.det (mem_filter.mp a).2.2.1 (mem_filter.mp b).2.2.1)
  exact_mod_cast unique

theorem triple_exceptional (P : Color V D) (x y : V) (i : Fin D) :
    (∑ j, ∑ t, if i ≠ j ∧ P.miss t i ∧ P.touches x y i j t then (1:ℝ) else 0) ≤ 4*D := by
  refine le_trans (b := ∑ _j : Fin D, (4:ℝ)) ?_ (by simp [nsmul_eq_mul,mul_comm])
  apply sum_le_sum
  intro j _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have bd : (univ.filter (fun t => i ≠ j ∧ P.miss t i ∧ P.touches x y i j t)).card ≤ 4 := by
    by_cases neq : i ≠ j
    · refine (card_le_card ?_).trans (exceptional_card (P := P) univ x y neq)
      intro t ht
      obtain ⟨_,_,m,a⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,m⟩,a⟩
    · have same : i = j := not_not.mp neq
      subst j
      simp
  exact_mod_cast bd

theorem triple_sum (P : Color V D) (x y : V) (E : Finset (V × V)) (i : Fin D) :
    mean (fun Q : Space P x y => ∑ j, ∑ t, triple Q.val E i j t) ≤
      (E.card:ℝ) + 4*D := by
  have hp : (0:ℝ) < Fintype.card (Space P x y) := by exact_mod_cast Fintype.card_pos
  unfold mean
  rw [div_le_iff₀ hp,mul_comm,← card_univ,← nsmul_eq_mul,← sum_const]
  have pre := sum_le_sum (s := (univ : Finset (Space P x y))) fun Q _ =>
    sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun t _ => triple_flip Q E i j t
  simp only [sum_add_distrib] at pre
  have eq : (∑ Q : Space P x y, ∑ j, ∑ t, triple (flipAt i j t Q).val E j i t) =
      ∑ Q : Space P x y, ∑ j, ∑ t, triple Q.val E j i t := by
    rw [sum_comm,sum_comm (s := (univ : Finset (Space P x y))) (t := (univ : Finset (Fin D)))]
    apply sum_congr rfl
    intro j _
    rw [sum_comm,sum_comm (s := (univ : Finset (Space P x y))) (t := (univ : Finset V))]
    apply sum_congr rfl
    intro t _
    exact Equiv.sum_comp (flipPerm P x y i j t) (fun Q => triple Q.val E j i t)
  rw [eq,← sum_add_distrib] at pre
  exact pre.trans (sum_le_sum fun Q _ =>
    add_le_add (triple_inverse Q.val E i) (triple_exceptional Q.val x y i))

end
end V6.FailOmit
