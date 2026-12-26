import V6.FailSelectUnbounded
import V6.RetainDispatchBase
import V6.LateSweep

/-! All four membership patterns at once. The indices u and v
in a draw are the eventual edge color and the eventual missing color.
Before the table conversion the first entry is v or u respectively. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}

open DCount
variable {i j : Fin D}

structure Draw (P : Color V D) (x : V) (g d i j : Fin D) : Prop where
  edge : i ∈ P.missing x
  miss : j ∈ P.missing x
  distinct : j ≠ i
  fixed_edge : g ∈ P.missing x → i = g
  fixed_label : d ∈ P.missing x → Dispatch.first P x g i j = d

theorem Draw.first_inside (k : Draw P x g d i j) :
    Dispatch.first P x g i j ∈ P.missing x := by
  unfold Dispatch.first
  split
  · exact k.miss
  · exact k.edge

theorem Draw.first_ne (k : Draw P x g d i j) :
    Dispatch.first P x g i j ≠ g := by
  by_cases h : g ∈ P.missing x
  · rw [Dispatch.first,if_pos h,← k.fixed_edge h]
    exact k.distinct
  exact fun eq => h (eq ▸ k.first_inside)

theorem first_mem (P : Color V D) (x : V) (g : Fin D) (T : Finset (Fin D))
    (safe : Disjoint ({i,j} : Finset (Fin D)) T) :
    Dispatch.first P x g i j ∉ T := by
  apply disjoint_left.mp safe
  unfold Dispatch.first
  split <;> simp

theorem Draw.on_edge (k : Draw P x g d i j) (ed : P.edge w t g) (mt : P.miss t d) :
    (Row.convert P x d (Dispatch.first P x g i j)).edge w t g := by
  have gd : g ≠ d := fun eq => mt ⟨w,eq ▸ P.symm ed⟩
  unfold Row.convert
  split
  · exact ed
  · exact (sweep_fixed k.first_ne.symm gd).mpr ed

variable [Fintype V]

theorem Draw.table (k : Draw P x g d i j) (tx : t ≠ x)
    (ed : P.edge w t g) (mt : P.miss t d) :
    (d ∉ P.missing x ∧ P.record x (Dispatch.first P x g i j) d = some t) ∨
    (g ∉ P.missing x ∧ t ∈ Late.lost (Row.convert P x d i) x g i j) ∨
      Test P x w t ∅ ∅ g d (Dispatch.first P x g i j) {i,j} := by
  by_cases hit : d ∉ P.missing x ∧ P.record x (Dispatch.first P x g i j) d = some t
  · exact .inl hit
  right
  have en : Entry P x t ∅ d (Dispatch.first P x g i j) := by
    refine ⟨mt,not_mem_empty _,k.first_inside,not_mem_empty _,k.fixed_label,?_⟩
    by_cases inside : d ∈ P.missing x
    · rw [k.fixed_label inside,Row.convert,if_pos inside]
      exact mt
    rw [Row.convert,if_neg inside]
    exact Direct.off_hit tx k.first_inside inside mt (fun m => hit ⟨inside,(mem_filter.mp m).2⟩)
  by_cases gi : g ∈ P.missing x
  · exact .inr ⟨ed,en,k.first_ne,.inr (.inl ⟨not_mem_empty _,gi,by
      rw [Dispatch.first,if_pos gi,k.fixed_edge gi]⟩)⟩
  have edge := k.on_edge ed mt
  have first := k.first_ne
  rw [Dispatch.first,if_neg gi] at en edge first ⊢
  let C := Row.convert P x d i
  by_cases next : (C.sweep x i g).miss t g
  case neg => exact .inl ⟨gi,mem_filter.mpr ⟨mem_univ _,tx,en.ok,.inl next⟩⟩
  by_cases last : (finish P x d i g j).miss t j
  case neg => exact .inl ⟨gi,mem_filter.mpr ⟨mem_univ _,tx,en.ok,.inr ⟨next,last⟩⟩⟩
  have free : ¬ C.link i g x t := by
    intro link
    rw [sweep_miss,if_neg (not_not.mpr link)] at next
    exact exclusive tx link en.ok next
  have changed : (C.sweep x i g).edge w t i := by
    apply Color.symm
    rw [sweep_edge,if_pos free,Equiv.swap_apply_left]
    exact C.symm edge
  exact .inr ⟨ed,en,first,.inr (.inr ⟨not_mem_empty _,gi,j,k.miss,not_mem_empty _,k.distinct,
    rfl,next,(sweep_fixed k.distinct.symm first).mpr changed,last⟩)⟩

end
end V6.FailSelect
