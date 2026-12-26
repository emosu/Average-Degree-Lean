import V6.PrepCore
import V6.Level

/-! A successful row preparation gives a move under both search rules.
At a mark there is no first edge of color a at x. -/
namespace V6.Row
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {x y z v : V} {a e : Fin D}
  {A I F W : Finset (Fin D)} {fixed : Bool} {j : ℕ}

def Stops (P : Color V D) (x y : V) (a : Fin D) (e : Fin D)
    (F : Finset (Fin D)) : Prop :=
  ∀ v, P.edge x v a → ¬ LimitedPlus P x y v F a e

/-- The first success rule from Section 4, including the prescribed
two colors in the palette of the move. -/
def UniformMove (P : Color V D) (x y : V) (a e : Fin D) (F : Finset (Fin D)) : Prop :=
  ∃ v, P.edge x v a ∧ ∃ K : Finset (Fin D),
    a ∈ K ∧ e ∈ K ∧ Disjoint K F ∧ (K ∩ P.missing x).card ≤ 8 ∧
    (K \ P.missing x).card ≤ 11 ∧ P.Moves x y v Kᶜ

def UniformSuccess (P : Color V D) (x y : V) (a e : Fin D) : Prop :=
  ∀ F : Finset (Fin D), a ∉ F → e ∉ F → F.card ≤ 2 → UniformMove P x y a e F

/-- F is empty at marks. At an unmarked failure it is one of the
admissible sets for which the first rule fails. -/
def UniformWitness (P : Color V D) (x y : V) (a e : Fin D)
    (F : Finset (Fin D)) : Prop :=
  (P.miss x a ∧ F = ∅) ∨
  (P.sees x a ∧ a ∉ F ∧ e ∉ F ∧ F.card ≤ 2 ∧ ¬ UniformMove P x y a e F)

theorem LimitedPlus.to_uniform (hp : LimitedPlus P x y v F a e) (hv : P.edge x v a) :
    UniformMove P x y a e F := by
  obtain ⟨S,T,sa,ta,sf,tf,cs,ct,ha,he,mv⟩ := hp
  refine ⟨v,hv,S ∪ T,mem_union_right _ ha,mem_union_right _ he,
    disjoint_union_left.mpr ⟨sf,tf⟩,(card_le_card ?_).trans cs,(card_le_card ?_).trans ct,mv⟩
  · intro i hi
    obtain ⟨hu,hi⟩ := mem_inter.mp hi
    exact (mem_union.mp hu).resolve_right fun h => disjoint_left.mp ta h hi
  · intro i hi
    obtain ⟨hu,hi⟩ := mem_sdiff.mp hi
    exact (mem_union.mp hu).resolve_left fun h => hi (sa h)

theorem UniformWitness.stops (h : UniformWitness P x y a e F) :
    Stops P x y a e F := by
  intro v hv hmv
  rcases h with ⟨m,_⟩|⟨_,_,_,_,no⟩
  · exact m ⟨v,hv⟩
  · exact no (hmv.to_uniform hv)

theorem uniform_failure (h : ¬ UniformSuccess P x y a e) :
    ∃ F, UniformWitness P x y a e F ∧ Stops P x y a e F := by
  have h' : ∃ F, UniformWitness P x y a e F := by
    by_cases hm : P.miss x a
    · exact ⟨∅,.inl ⟨hm,rfl⟩⟩
    unfold UniformSuccess at h
    push_neg at h
    obtain ⟨F,na,ne,cs,no⟩ := h
    exact ⟨F,.inr ⟨not_not.mp hm,na,ne,cs,no⟩⟩
  obtain ⟨F,w⟩ := h'
  exact ⟨F,w,w.stops⟩

theorem level_stops (ha : A = P.missing x)
    (hw : P.witness x y z a e fixed A I j W) :
    Stops P x y a e ((A \ I) ∪ W) := by
  intro v hv hmv
  have m : P.levelMove x y a e fixed A I j W := by
    obtain ⟨v',hv',K,ka,ke,dis,ci,co,mov⟩ := hmv.to_uniform hv
    rw [← ha] at ci co
    exact ⟨v',hv',K,ka,ke,dis,co.trans (Nat.le_add_right _ _),
      fun _ => ci.trans (Nat.le_add_right _ _),mov⟩
  rcases hw with ⟨no,rfl⟩|⟨_,ξ,rfl,_,no⟩
  · exact no m
  · exact no m

theorem level_failure (ha : A = P.missing x)
    (hs : ¬ P.success x y z a e fixed A I j) :
    ∃ W, P.witness x y z a e fixed A I j W ∧ Stops P x y a e ((A \ I) ∪ W) := by
  obtain ⟨W,hw⟩ := choose_witness hs
  exact ⟨W,hw,level_stops ha hw⟩

end
end V6.Row
