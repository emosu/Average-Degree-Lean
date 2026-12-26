import V6.FailRestoreBase
namespace V6.Restore
open Color Finset Loss
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {s z f : ℝ}
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t : V}
  {η ξ : Fin D} {A I : Finset (Fin D)} {Z : Finset V}
  {W : V → Finset (Fin D)} {J : Type} [Fintype J] [DecidableEq J]
variable {G : Graph V} {S : Finset V} {R : Fin D → V → Finset (V × V)}
variable {ν β c i : Fin D} {B : Finset (Fin D)} {w : V}

def tips (p : Option V) := univ.filter fun t => p = some t

theorem tips_small (p : Option V) : (tips p).card ≤ 1 := by
  apply card_le_one.mpr
  exact fun _ h _ h' => Option.some.inj ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)

def stops (P : Color V D) (x : V) (β c i : Fin D) :=
  if c ∈ P.missing x then tips (P.endpoint x c β)
  else tips (P.endpoint x i c) ∪ tips ((P.sweep x i c).endpoint x i β)

theorem stops_small (P : Color V D) (x : V) (β c i : Fin D) : (stops P x β c i).card ≤ 2 := by
  unfold stops
  split
  · exact (tips_small _).trans (by decide)
  · exact (card_union_le _ _).trans (Nat.add_le_add (tips_small _) (tips_small _))

theorem hits (hb : β ∉ P.missing x) (tx : t ≠ x) (see : P.sees t β)
    (no : ¬ can P x t β B) (hc : c ∈ P.missing t \ B) (hi : i ∈ P.missing x \ B) :
    t ∈ stops P x β c i := by
  have mc := mem_missing.mp (mem_sdiff.mp hc).1
  have mi := mem_missing.mp (mem_sdiff.mp hi).1
  have bo : ¬P.miss x β := mt mem_missing.mpr hb
  unfold stops
  split
  · rename_i ins
    have path : P.link c β x t := by
      by_contra out
      exact no ⟨c,mem_sdiff.mpr ⟨ins,(mem_sdiff.mp hc).2⟩,P,.inl rfl,mc,out⟩
    exact mem_filter.mpr ⟨mem_univ _,endpoint_of (mem_missing.mp ins) bo ⟨tx,path,.inl mc⟩⟩
  · rename_i out
    by_cases p : P.link i c x t
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_univ _,endpoint_of mi (mt mem_missing.mpr out) ⟨tx,p,.inr mc⟩⟩)
    have mx : (P.sweep x i c).miss t i := (off_path p).2.mpr mc
    have q : (P.sweep x i c).link i β x t := by
      by_contra free
      have ne : c ≠ β := fun h => mc (h.symm ▸ see)
      exact no ⟨i,hi,P.sweep x i c,.inr ⟨c,mem_sdiff.mpr ⟨(mem_sdiff.mp hc).1,
        by simp only [mem_union,mem_insert,not_or]; exact ⟨out,ne,(mem_sdiff.mp hc).2⟩⟩,rfl⟩,mx,free⟩
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,endpoint_of
      (sweep_at_x.mpr mi) (mt sweep_at_x.mp bo) ⟨tx,q,.inl mx⟩⟩)

def trials (P : Color V D) (x : V) (β : Fin D) (t : V) :=
  (univ ×ˢ P.missing x).filter fun p => t ∈ stops P x β p.1 p.2

theorem trial_lower (hb : β ∉ P.missing x) (bad_t : bad P x t β ν) :
    ((P.missing t).card-100)*((P.missing x).card-100) ≤ (trials P x β t).card := by
  obtain ⟨⟨tx,see,_⟩,B,bc,_,_,no⟩ := bad_t
  have sub : (P.missing t \ B) ×ˢ (P.missing x \ B) ⊆ trials P x β t := by
    intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,(mem_sdiff.mp b).1⟩,hits hb tx see no a b⟩
  have u := card_le_card sub
  rw [card_product] at u
  exact le_trans (Nat.mul_le_mul ((Nat.sub_le_sub_left bc _).trans (le_card_sdiff _ _))
    ((Nat.sub_le_sub_left bc _).trans (le_card_sdiff _ _))) u

end
end V6.Restore