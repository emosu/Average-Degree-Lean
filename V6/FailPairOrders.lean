import V6.FailPairActual

/-! Loss terms A₁ and A₂ for ordered pairs of entries. On a failed
table test after a successful conversion the second edge color really
is lost in the two-sweep experiment. -/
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

def lostTable (P : Color V D) (x t : V) (I : Finset (Fin D)) (g d : Fin D) :=
  I.offDiag.filter fun k => t ∈ Late.lost (P.sweep x k.1 d) x g k.1 k.2

def lostRow (P : Color V D) (x t : V) (I : Finset (Fin D))
    (g d β : Fin D) (p : V × V) :=
  I.offDiag.filter fun k =>
    t ≠ x ∧ Retain.UnpaidLoss (finish P x d k.1 g k.2) x p.1 p.2 t β k.1 k.2

def tableCost (P : Color V D) (x : V) (A I : Finset (Fin D))
    (d : Fin D) (t : V) (p : V × V) :=
  ∑ g ∈ Aᶜ, if P.edge p.2 t g then rate I (lostTable P x t I g d) else 0

def rowCost (P : Color V D) (x : V) (A I : Finset (Fin D))
    (d : Fin D) (t : V) (p : V × V) :=
  ∑ g ∈ Aᶜ, ∑ β ∈ Aᶜ, rate I (lostRow P x t I g d β p)

theorem failed_table (ins : I ⊆ P.missing x)
    (ed : P.edge w t g) (md : P.miss t d)
    (out : d ∉ P.missing x) (og : g ∉ P.missing x) :
    second P x w t I g d ⊆ lostTable P x t I g d := by
  rintro ⟨i,j⟩ h
  obtain ⟨diag,nf,ns⟩ := mem_filter.mp h
  obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp diag
  have tx : t ≠ x := by rintro rfl; exact out (mem_missing.mpr md)
  have cv : (P.sweep x i d).miss t i := Direct.off_hit tx (ins hi) out md
    (fun m => nf (mem_filter.mpr ⟨hi,(mem_filter.mp m).2⟩))
  refine mem_filter.mpr ⟨diag,mem_filter.mpr ⟨mem_univ _,tx,cv,?_⟩⟩
  change ¬ ((P.sweep x i d).sweep x i g).miss t g ∨
    (((P.sweep x i d).sweep x i g).miss t g ∧
      ¬ (((P.sweep x i d).sweep x i g).sweep x j g).miss t j)
  by_cases mg : ((P.sweep x i d).sweep x i g).miss t g
  · refine .inr ⟨mg,fun mj => ns ?_⟩
    have ig : i ≠ g := by rintro rfl; exact og (ins hi)
    have gd : g ≠ d := by rintro rfl; exact md ⟨w,P.symm ed⟩
    have link : ¬ (P.sweep x i d).link i g x t := by
      intro l
      rw [sweep_miss,if_neg (not_not.mpr l)] at mg
      exact exclusive tx l cv mg
    have edge : ((P.sweep x i d).sweep x i g).edge w t i := by
      apply Color.symm
      rw [sweep_edge,if_pos link,Equiv.swap_apply_left]
      exact (sweep_fixed ig.symm gd).mpr (P.symm ed)
    have en : Entry P x t ∅ d i :=
      ⟨md,not_mem_empty _,ins hi,not_mem_empty _,fun v => (out v).elim,by
        simpa only [Row.convert,if_neg out] using cv⟩
    refine ⟨ed,en,ig,.inr (.inr ⟨not_mem_empty _,og,j,ins hj,not_mem_empty _,ne.symm,
      rfl,?_⟩)⟩
    simp only [finish,Row.convert,if_neg out]
    exact ⟨mg,(sweep_fixed ne ig).mpr edge,mj⟩
  exact .inl mg

theorem table_cost_le (hm : 11 ≤ (I.card:ℝ)) (ins : I ⊆ P.missing x)
    (ed : P.edge p.2 t g) (md : P.miss t d)
    (out : d ∉ P.missing x) (og : g ∉ P.missing x) :
    rate I (second P x p.2 t I g d) ≤ tableCost P x (P.missing x) I d t p := by
  have le : rate I (second P x p.2 t I g d) ≤ rate I (lostTable P x t I g d) :=
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (failed_table ins ed md out og)))
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  unfold tableCost
  refine le.trans (le_trans ?_ (single_le_sum (fun _ _ => ?_) (mem_compl.mpr og)))
  · rw [if_pos ed]
  split
  · exact rate_nonneg hm _
  exact le_rfl

end
end V6.FailWalk
