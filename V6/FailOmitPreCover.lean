import V6.FailOmitPreWitness

/-! Preliminary splitting of the actual length-two walks. In particular,
of the two orientations of the blank, the one ending at x is already a
return to x and does not require another charge. -/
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

theorem alternatives (f : Frame G P x y) (yz : P.edge y z a)
    (hw : w ∈ G.N z) (ht : t ∈ G.N w)
    (e : Fin D) (fixed : Bool) (R F : Finset (Fin D)) :
    t ∈ live G P x y z w a e fixed R F ∨
    (∃ β ∈ F, P.edge z w β) ∨ t = x ∨ (w = x ∧ t = y) ∨ t = z ∨
    (∃ β ∈ P.missing x \ R, P.edge z w β) ∨
    (∃ g ∈ excluded P x a e fixed F, P.edge w t g) := by
  have zw : P.adj z w := by
    rcases (f.E z w).mpr (mem_N.mp hw) with adj|⟨zx,_⟩|⟨_,zy⟩
    · exact adj
    · exact (f.B.empty ⟨_,zx ▸ P.symm yz⟩).elim
    exact (P.loop (zy ▸ yz)).elim
  by_cases tx : t = x
  · exact .inr (.inr (.inl tx))
  by_cases byx : w = x ∧ t = y
  · exact .inr (.inr (.inr (.inl byx)))
  by_cases tz : t = z
  · exact .inr (.inr (.inr (.inr (.inl tz))))
  obtain ⟨β,eb⟩ := zw
  have wt : P.adj w t := ((f.E w t).mpr (mem_N.mp ht)).resolve_right
    (fun d => d.elim byx (fun p => tx p.1))
  obtain ⟨g,eg⟩ := wt
  by_cases wb : β ∈ F
  · exact .inr (.inl ⟨_,wb,eb⟩)
  by_cases rb : β ∈ P.missing x \ R
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_,rb,eb⟩)))))
  by_cases gone : g ∈ excluded P x a e fixed F
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_,gone,eg⟩)))))
  exact .inl (mem_filter.mpr ⟨ht,Ne.symm tx,Ne.symm tz,β,g,eb,
    fun no => (mem_union.mp no).elim rb wb,eg,gone⟩)

private theorem pay {A B C D E F H : Prop} [Decidable A] [Decidable B] [Decidable C]
    [Decidable D] [Decidable E] [Decidable F] [Decidable H] {q p : ℝ}
    (hp : 0 ≤ q) (cap : q ≤ p) (cover : A ∨ B ∨ C ∨ D ∨ E ∨ F ∨ H) :
    q ≤ (if A then q else 0) + (if B then q else 0) + (if C then q else 0) +
      (if D then q else 0) + (if E then q else 0) + (if F then q else 0) +
      (if H then p else 0) := by
  have n (P : Prop) [Decidable P] : 0 ≤ if P then q else 0 := ite_nonneg hp le_rfl
  have a := n A
  have b := n B
  have c := n C
  have d := n D
  have e := n E
  have f := n F
  have h : 0 ≤ if H then p else 0 := ite_nonneg (hp.trans cap) le_rfl
  rcases cover with k|k|k|k|k|k|k <;> simp only [if_pos k] at * <;> linarith

theorem split_row (f : Frame G P x y) (yz : P.edge y z a)
    (lp : ∀ t, 0 ≤ L t) (cap : ∀ t, L t ≤ G.p D t) (hw : w ∈ G.N z)
    (e : Fin D) (fixed : Bool) (R F : Finset (Fin D)) :
    (∑ t ∈ G.N w, L t) ≤
    (∑ t ∈ live G P x y z w a e fixed R F, L t) +
    (if ∃ β ∈ F, P.edge z w β then ∑ t ∈ G.N w, L t else 0) +
    (if x ∈ G.N w then L x else 0) +
    (if w = x then (D:ℝ) else 0) + G.p D z +
    (if ∃ β ∈ P.missing x \ R, P.edge z w β then ∑ t ∈ G.N w, L t else 0) +
    (∑ t ∈ G.N w, if ∃ g ∈ excluded P x a e fixed F, P.edge w t g then (G.p D t:ℝ) else 0) := by
  have q := sum_le_sum (s := G.N w) fun t ht =>
    pay (lp t) (cap t) (alternatives f yz hw ht e fixed R F)
  simp only [sum_add_distrib,sum_ite_irrel,sum_const_zero,sum_ite_eq'] at q
  have s : (G.N w).filter (· ∈ live G P x y z w a e fixed R F) =
      live G P x y z w a e fixed R F := by
    rw [filter_mem_eq_inter]
    exact inter_eq_right.mpr (filter_subset _ _)
  rw [← sum_filter,s] at q
  refine q.trans (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl ?_) ?_) le_rfl) le_rfl)
  · by_cases wx : w = x
    · simp only [wx,true_and,if_true,sum_ite_eq']
      split
      · exact (cap y).trans (Nat.cast_le.mpr (by unfold Graph.p; omega))
      · exact Nat.cast_nonneg _
    · simp [wx]
  · split
    · exact cap z
    · exact Nat.cast_nonneg _

end
end V6.FailOmit
