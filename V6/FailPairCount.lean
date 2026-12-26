import V6.FailPairSets

/-! Ordered pairs whose first entry is available even after excluding
the two padded colors. Counting only these pairs captures the extra
partners of the lost first entries without charging them twice. -/
namespace V6.FailWalk
open Color Finset Row DCount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {V : Type} {D : ℕ} {P : Color V D} {x y w t : V}
    {d g i j η : Fin D} {A I N H K : Finset (Fin D)}
    {Z : Finset V} {W : V → Finset (Fin D)}
    {opened : Fin D → Fin D → Prop}

def rectangle (N F : Finset (Fin D)) :=
  ((N \ F) ×ˢ N) \ (N \ F).diag

theorem mem_rectangle {F : Finset (Fin D)} {p : Fin D × Fin D} :
    p ∈ rectangle N F ↔ p ∈ N.offDiag ∧ p.1 ∉ F := by
  simp only [rectangle,mem_sdiff,mem_product,mem_diag,mem_offDiag]
  tauto

theorem card_rectangle (N F : Finset (Fin D)) :
    ((rectangle N F).card:ℝ) = ((N \ F).card:ℝ)*((N.card:ℝ)-1) := by
  have sub : (N \ F).diag ⊆ (N \ F) ×ˢ N := by
    intro a b
    obtain ⟨i,e⟩ := mem_diag.mp b
    exact mem_product.mpr ⟨i,e ▸ (mem_sdiff.mp i).1⟩
  rw [rectangle,card_sdiff sub,Nat.cast_sub (card_le_card sub),
    card_product,diag_card,Nat.cast_mul]
  ring

theorem double_count {U : Finset (Fin D × Fin D)} {E : Finset (Finset (Fin D))}
    (realize : ∀ p ∈ U, p.1 ≠ p.2 ∧ ({p.1,p.2} : Finset (Fin D)) ∈ E)
    (two : ∀ S ∈ E, S.card = 2) :
    U.card ≤ 2*E.card := by
  have bound : (E.sigma (fun s => s)).card = 2*E.card := by
    rw [card_sigma]
    calc
      _ = ∑ _ ∈ E, 2 := sum_congr rfl fun s hs => two s hs
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  rw [← bound]
  let f (p : Fin D × Fin D) : Σ _ : Finset (Fin D), Fin D := ⟨{p.1,p.2},p.1⟩
  apply card_le_card_of_injOn f
  · intro p hp
    exact mem_sigma.mpr ⟨(realize p hp).2,mem_insert_self _ _⟩
  rintro ⟨i,j⟩ p ⟨k,l⟩ q eq
  have h₁ : ({i,j} : Finset (Fin D)) = {k,l} := congrArg Sigma.fst eq
  have h₂ : i = k := congrArg (fun s : Σ _ : Finset (Fin D), Fin D => s.2) eq
  have h₃ : i ≠ j := (realize _ p).1
  subst k
  have jl : j = l := by
    have h : j ∈ ({i,l} : Finset (Fin D)) :=
      h₁ ▸ (show j ∈ ({i,j} : Finset (Fin D)) by simp)
    simpa [h₃.symm] using h
  rw [jl]

theorem Restricted.count (h : Restricted P x w t I H K N g d) :
    (rectangle N (first P x t I d)).card ≤
      2*(pairs P x w t H K N g d).card + (second P x w t I g d).card := by
  let S := rectangle N (first P x t I d)
  let L := second P x w t I g d
  have bound : (S \ L).card ≤ 2*(pairs P x w t H K N g d).card := by
    refine double_count (fun p hp => ?_) (fun s hs =>
      (mem_powersetCard.mp (mem_filter.mp hs).1).2)
    obtain ⟨m,n⟩ := mem_sdiff.mp hp
    obtain ⟨ij,ok⟩ := mem_rectangle.mp m
    obtain ⟨hi,hj,ne⟩ := mem_offDiag.mp ij
    exact ⟨ne,h.realize hi hj ne (by
      by_contra no
      exact n (mem_filter.mpr ⟨offDiag_mono h.sub ij,ok,no⟩))⟩
  have le := le_card_sdiff L S
  change S.card ≤ _ + L.card
  omega

theorem Mandatory.count (h : Mandatory P x w t I g d opened) :
    (rectangle I (first P x t I d)).card ≤
      (second P x w t I g d).card + (third P x w t I g d opened).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  obtain ⟨diag,ok⟩ := mem_rectangle.mp hp
  by_cases st : stage P x w t g d p.1 p.2
  · exact mem_union_right _ (mem_filter.mpr ⟨diag,ok,st,h p diag st⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨diag,ok,st⟩)

end
end V6.FailWalk
