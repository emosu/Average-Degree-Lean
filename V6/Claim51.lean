import V6.PrepOffers
import V6.RowWitness

/-! Claim 5.1. We use the same opening at both edges of a row. -/
namespace V6.Row
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P B Q : Color V D} {x y z t u w : V}
  {a e b g h d r f s i j : Fin D} {H K I O F A S T : Finset (Fin D)}
  {L : Sites V}

variable [Fintype V] {n : ℕ} {A₁ A₂ A₃ A₄ : Finset (Fin D)}

/-- The two edges and the condition that the opening avoids their colors. -/
structure RowPair (P : Color V D) (L : Sites V) (I O : Finset (Fin D)) (g h : Fin D) : Prop where
  left : P.edge L.w L.t g
  right : P.edge L.w L.u h
  avoidL : g ∉ I ∪ O
  avoidR : h ∉ I ∪ O

theorem RowPair.ne (ed : RowPair P L I O g h) : g ≠ h := by
  rintro rfl
  exact L.tu (P.det ed.left ed.right)

theorem four_impossible (o : Opened P B L F I O a e b)
    (ed : RowPair P L I O g h) (stop : Stops P L.x L.y a e F)
    (sep : Apart g d r h f s (shield F I O a e))
    (one : DoFull P L.x L.w L.t (shield F I O a e) (insert e (insert a I)) g d A₁)
    (two : DoSingle P B L.x L.t (shield F I O a e) (insert e (insert a I)) r A₂)
    (three : DoFull P L.x L.w L.u (shield F I O a e) (insert e (insert a I)) h f A₃)
    (four : DoSingle P B L.x L.u (shield F I O a e) (insert e (insert a I)) s A₄)
    (da : Disjoint A₁ A₂) (db : Disjoint A₃ A₄)
    (dc : Disjoint (A₁ ∪ A₂) (A₃ ∪ A₄)) : False := by
  have ot (c) (hc : P.edge L.w L.t c) : B.edge L.w L.t c := by
    obtain rfl := P.uniq hc ed.left
    exact (o.stage.off.keep _ _ _ ed.avoidL).mpr hc
  have ou (c) (hc : P.edge L.w L.u c) : B.edge L.w L.u c := by
    obtain rfl := P.uniq hc ed.right
    exact (o.stage.off.keep _ _ _ ed.avoidR).mpr hc
  obtain ⟨J₁,s₁,h₁⟩ := one
  obtain ⟨J₂,s₂,h₂⟩ := two
  obtain ⟨J₃,s₃,h₃⟩ := three
  obtain ⟨J₄,s₄,h₄⟩ := four
  obtain ⟨_,v,hv,m⟩ := patch_row o ot ou h₁ h₂ h₃ h₄ sep.last da db dc
    (sep.one.mono s₁ s₂) (sep.two.mono s₃ s₄)
    (sep.both.mono (union_subset_union s₁ s₂) (union_subset_union s₃ s₄))
  exact stop v hv m

private theorem two_size (d r : Fin D) :
    ({d,r} : Finset (Fin D)).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

private theorem one_size (d r : Fin D) :
    (({d,r} : Finset (Fin D)) \ {d}).card ≤ 1 := by
  apply le_trans (b := ({r} : Finset (Fin D)).card) _ (by simp)
  apply card_le_card
  intro i hi
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
  exact (mem_insert.mp hm).resolve_left (fun he => hn (by simp [he]))

/-- A row at a failure cannot support four such labels. The full
preparation is used at the first label of each pair. -/
theorem flexible_row (o : Opened P B L F I O a e b)
    (ed : RowPair P L I O g h) (stop : Stops P L.x L.y a e F)
    (hn : 4 ≤ n) (dis : Distinct d r f s) (dh : d ≠ h) (fg : f ≠ g)
    (ft : Flexible P L.x L.w L.t (shield F I O a e) (insert e (insert a I)) g d n)
    (et : Extra P B L.x L.w L.t (shield F I O a e) (insert e (insert a I)) g h r n)
    (fu : Flexible P L.x L.w L.u (shield F I O a e) (insert e (insert a I)) h f n)
    (eu : Extra P B L.x L.w L.u (shield F I O a e) (insert e (insert a I)) h g s n) : False := by
  have sep := separate ed.ne dh fg (et.edges shield_sub) (eu.edges shield_sub) dis
  have small : (({s} : Finset (Fin D)) \ shield F I O a e).card ≤ 1 :=
    (card_le_card sdiff_subset).trans (by simp)
  obtain ⟨_,_,_,_,o₁,o₂,o₃,o₄,da,db,dc⟩ := Slot.choose_four
    (ft.full_choices hn shield_sub) (et.choices hn)
    (fu.full_choices hn shield_sub) (eu.choices hn)
    (two_size _ _) (two_size _ _) small (one_size _ _) (one_size _ _)
    sep.one sep.two sep.both
  exact four_impossible o ed stop sep o₁ o₂ o₃ o₄ da db dc

/-- Claim 5.1, for the witness chosen by the first rule in Section 4. -/
theorem claim_5_1 (o : Opened P B L F I O a e b)
    (ed : RowPair P L I O g h) (hz : UniformWitness P L.x L.y a e F)
    (dis : Distinct d r f s) (dh : d ≠ h) (fg : f ≠ g)
    (ft : Flexible P L.x L.w L.t (shield F I O a e) (insert e (insert a I)) g d 4)
    (et : Extra P B L.x L.w L.t (shield F I O a e) (insert e (insert a I)) g h r 4)
    (fu : Flexible P L.x L.w L.u (shield F I O a e) (insert e (insert a I)) h f 4)
    (eu : Extra P B L.x L.w L.u (shield F I O a e) (insert e (insert a I)) h g s 4) : False :=
  flexible_row o ed hz.stops (le_refl _) dis dh fg ft et fu eu

end
end V6.Row
