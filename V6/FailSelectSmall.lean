import V6.FailSelectLabels
import V6.JointPaletteSmall

/-! Small terminals. One fixed opening serves the whole row. Its
exceptional last edges are controlled by seven edge colors and three
colors whose absence determines a small set of neighbors. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}


def exceptional (P : Color V D) (x y z w : V) (a e β : Fin D) (fixed : Bool)
    (R W I O : Finset (Fin D)) (X : Finset V) :=
  X.filter fun t => ∃ g, Terminal P x y z w t (excluded P x a e fixed W) g ∧
    (g ∈ I ∪ O ∨ 2 ≤ (flex P x w t a e β fixed R W I O g).card)

theorem ordinary (ht : t ∈ X) (t₀ : Terminal P x y z w t (excluded P x a e fixed W) g)
    (hn : t ∉ exceptional P x y z w a e β fixed R W I O X) :
    g ∉ I ∪ O ∧
      (P.missing t).card ≤ (charges P x w t a e β fixed R W I O g).card + 1 +
        (P.missing t ∩ omissions P x a e β fixed W I O).card := by
  have no := not_or.mp (show ¬ (g ∈ I ∪ O ∨ 2 ≤ (flex P x w t a e β fixed R W I O g).card)
    from fun hu => hn (mem_filter.mpr ⟨ht,g,t₀,hu⟩))
  refine ⟨no.1,?_⟩
  have := charges_cover P x w t a e β fixed R W I O g
  have := no.2
  omega

variable [Fintype V]

theorem Base.exception_cover (s : Base P x y z w a e β fixed R W l)
    (op : opening P B x y z w a e R W I O) (X : Finset V) :
    ∃ E H : Finset (Fin D), E.card ≤ 7 ∧ H.card ≤ 3 ∧
      ∀ t ∈ exceptional P x y z w a e β fixed R W I O X,
        (∃ g ∈ E, P.edge w t g) ∨ (∃ d ∈ H, P.miss t d) := by
  have io : (I ∪ O).card ≤ 5 := (card_union_le _ _).trans (Nat.add_le_add op.stage.ic op.stage.oc)
  by_cases yes : ∃ t ∈ X, ∃ g, Terminal P x y z w t (excluded P x a e fixed W) g ∧
      g ∉ I ∪ O ∧ 2 ≤ (flex P x w t a e β fixed R W I O g).card
  case neg =>
    refine ⟨I ∪ O,∅,by omega,by simp,?_⟩
    intro t ht
    obtain ⟨xt,g,ed,hg⟩ := mem_filter.mp ht
    refine .inl ⟨g,?_,ed.edge⟩
    exact of_not_not fun ng => yes ⟨t,xt,g,ed,ng,hg.resolve_left ng⟩
  obtain ⟨t,_,g,t₀,ng,sz⟩ := yes
  obtain ⟨p,pt⟩ := pair_of_two sz
  refine ⟨(I ∪ O) ∪ {p true,p false},{g,p true,p false},
    (card_union_le _ _).trans (Nat.add_le_add io card_le_two),card_le_three,?_⟩
  intro u hu
  obtain ⟨_,h,u₀,hh⟩ := mem_filter.mp hu
  by_cases hit : h ∈ (I ∪ O) ∪ {p true,p false}
  · exact .inl ⟨h,hit,u₀.edge⟩
  have nh := fun e => hit (mem_union_left _ e)
  have ph (i : Bool) : p i ≠ h := by
    intro eq
    exact hit (mem_union_right _ (by cases i <;> simp [← eq]))
  by_cases gh : g = h
  · subst h
    have tu := P.det t₀.edge u₀.edge
    subst u
    exact .inr ⟨p true,by simp,(flex_info (pt.mem true)).1⟩
  obtain ⟨q,qu⟩ := pair_of_two (hh.resolve_left nh)
  right
  by_contra none
  have fresh (j : Bool) : q j ∉ ({g,p true,p false} : Finset (Fin D)) :=
    fun m => none ⟨q j,m,(flex_info (qu.mem j)).1⟩
  simp only [mem_insert,mem_singleton,not_or] at fresh
  exact s.impossible op t₀ u₀ ng nh gh pt qu ph (fun j => (fresh j).1)
    (fun i j => by cases i; exact Ne.symm (fresh j).2.2; exact Ne.symm (fresh j).2.1)

end
end V6.FailSelect
