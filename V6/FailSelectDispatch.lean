import V6.FailSelectPrefix
import V6.FailSelectTable

/-! Pointwise dispatch in the unbounded range. Every unrestricted
draw outside the bounded set T is charged to F₁, A₁ or A₂, with
incidences recorded in the coloring where that stage begins. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}

open DCount
variable {i j : Fin D}

def RowLoss (P : Color V D) (x z w t : V) (β g d i j : Fin D) :=
  β ∉ P.missing x ∧
    UnpaidLoss (Dispatch.post P x g d i j) x z w t β i j

theorem Draw.post (k : Draw P x g d i j)
    (loss : LateLoss P x z w t β g d (Dispatch.first P x g i j) {i,j}) :
    UnpaidLoss (Dispatch.post P x g d i j) x z w t β i j := by
  rcases loss with ⟨gi,_,loss⟩|⟨go,r,_,ne,eq,loss⟩
  · rw [Dispatch.post,if_pos gi]
    rw [Dispatch.first,if_pos gi] at loss
    exact (k.fixed_edge gi).symm ▸ loss
  rw [Dispatch.post,if_neg go]
  simp only [Dispatch.first,if_neg go] at eq ne loss
  have rj : r = j := by
    have m : r ∈ ({i,j} : Finset (Fin D)) := by rw [eq]; simp
    exact mem_singleton.mp ((mem_insert.mp m).resolve_left ne)
  exact rj ▸ loss

variable [Fintype V]

def TableLoss (P : Color V D) (x y z w t : V) (e g d i j : Fin D) (l : ℕ) :=
  let C := Row.convert P x d i
  g ∉ P.missing x ∧ C.edge w t g ∧ Persistent P C x y z e l ∧ t ∈ Late.lost C x g i j

def FirstLoss (P : Color V D) (x t : V) (g d i j : Fin D) :=
  d ∉ P.missing x ∧ P.record x (Dispatch.first P x g i j) d = some t

theorem Base.dispatch (s : Base P x y z w a e β false R W (l+1))
    (t₀ : Terminal P x y z w t (excluded P x a e false W) g)
    (dm : d ∈ tests P x y z w t a e β false R W g) :
    ∃ T ⊆ P.missing x, T.card ≤ 15 ∧ g ∉ T ∧ d ∉ T ∧
      ∀ i j, Draw P x g d i j → Disjoint ({i,j} : Finset (Fin D)) T →
        FirstLoss P x t g d i j ∨ TableLoss P x y z w t e g d i j l ∨ RowLoss P x z w t β g d i j := by
  obtain ⟨T,ti,ts,tg,td,sub,c⟩ := s.unbounded_bans t₀ dm
  refine ⟨T,ti,ts,tg,td,?_⟩
  intro i j k dj
  have m := (mem_filter.mp dm).1
  simp only [lateLabels,mem_sdiff,mem_missing,union_empty,mem_insert,not_or] at m
  rcases k.table t₀.xt.symm t₀.edge m.1 with hit|⟨go,loss⟩|ok
  · exact .inl hit
  · have fi : i ∉ excluded P x a e false W := fun h =>
      disjoint_left.mp dj (mem_insert_self _ _) (sub (mem_inter.mpr ⟨h,k.edge⟩))
    have eg := k.on_edge t₀.edge m.1
    rw [Dispatch.first,if_neg go] at eg
    exact .inr (.inl ⟨go,eg,s.prefix k.edge fi m.2.2,loss⟩)
  obtain ⟨bo,loss⟩ := c _ _ ok dj
  exact .inr (.inr ⟨bo,k.post loss⟩)

end
end V6.FailSelect
