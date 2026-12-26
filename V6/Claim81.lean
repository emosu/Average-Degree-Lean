import V6.Claim51
import V6.PairChoice

/-! The two definitions of flexibility in Section 8. In the fixed range
the graph is a set of unordered two-element subsets of the available
palette. Its edges come from actual successful runs of the table. -/
namespace V6.Row
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P B Q : Color V D} {x y z t u w : V}
  {a e b g h d r f s i j : Fin D} {H K I O F A S T : Finset (Fin D)}
  {L : Sites V}

variable {N R W : Finset (Fin D)} {p q : Fin D}

def entries (P : Color V D) (x t : V) (H N : Finset (Fin D)) (d : Fin D) :=
  N.filter fun i => Entry P x t H d i

def pairs (P : Color V D) (x w t : V) (H K N : Finset (Fin D)) (g d : Fin D) :=
  (N.powersetCard 2).filter fun S => ∃ i, Test P x w t H K g d i S

def FixedFlex (P : Color V D) (x w t : V) (H K N : Finset (Fin D)) (g d : Fin D) :=
  let U := entries P x t H N d
  let E := pairs P x w t H K N g d
  5 ≤ U.card ∧ N.card ≤ E.card ∧ (U.card = 5 → ∃ S ∈ E, ¬ S ⊆ U)

theorem FixedFlex.select (fl : FixedFlex P x w t H K N g d) :
    Select.Flex N (entries P x t H N d) (pairs P x w t H K N g d) :=
  ⟨filter_subset _ _,fl.1,fun _ hm => mem_powersetCard.mp (mem_filter.mp hm).1,
   fl.2.1,fl.2.2⟩

theorem from_entry (hp : p ∈ entries P x t H N d) (B : Color V D) (K : Finset (Fin D)) :
    DoSingle P B x t H K d {p} := (mem_filter.mp hp).2.single B K

theorem from_pair (kh : K ⊆ H) (hs : S ∈ pairs P x w t H K N g d) :
    DoFull P x w t H K g d S := by
  obtain ⟨i,ht⟩ := (mem_filter.mp hs).2
  exact ht.full kh

structure FourLabels (g h : Fin D) (d f : Bool → Fin D) : Prop where
  d_ne : ∀ i, d i ≠ d (!i)
  f_ne : ∀ i, f i ≠ f (!i)
  cross : ∀ i j, d i ≠ f j
  left : ∀ i, d i ≠ g ∧ d i ≠ h
  right : ∀ i, f i ≠ g ∧ f i ≠ h

variable {l m : Bool → Fin D}

theorem FourLabels.distinct (labs : FourLabels g h l m) (i j : Bool) :
    Distinct (l i) (l (!i)) (m j) (m (!j)) := by
  refine ⟨labs.d_ne i,labs.f_ne j,?_⟩
  simp [fun i j => Ne.symm (labs.cross i j)]

theorem FourLabels.apart (labs : FourLabels g h l m) (gh : g ≠ h)
    (i j : Bool) (H : Finset (Fin D)) :
    Apart g (l i) (l (!i)) h (m j) (m (!j)) H := by
  obtain ⟨lg,lh⟩ := labs.left (!i)
  obtain ⟨mg,mh⟩ := labs.right (!j)
  exact separate gh (labs.left i).2 (labs.right j).1
    (by simp [Ne.symm lg,Ne.symm lh]) (by simp [Ne.symm mg,Ne.symm mh]) (labs.distinct i j)

variable [Fintype V]

theorem fixed_row (o : Opened P B L F I O a e b)
    (ed : RowPair P L I O g h) (stop : Stops P L.x L.y a e F)
    (hn : 9 ≤ N.card) (labs : FourLabels g h l m)
    (ft : ∀ i, FixedFlex P L.x L.w L.t (shield F I O a e) (insert e (insert a I)) N g (l i))
    (fu : ∀ j, FixedFlex P L.x L.w L.u (shield F I O a e) (insert e (insert a I)) N h (m j)) :
    False := by
  obtain ⟨i,j,X,Y,p,q,hX,hY,ds,hp,hq,pq,hp',hq'⟩ :=
    Select.choose_pairs hn (fun i => (ft i).select) (fun j => (fu j).select)
  have px : p ∉ X := fun hm => hp' (mem_union_left _ hm)
  have py : p ∉ Y := fun hm => hp' (mem_union_right _ hm)
  have qx : q ∉ X := fun hm => hq' (mem_union_left _ hm)
  have qy : q ∉ Y := fun hm => hq' (mem_union_right _ hm)
  exact four_impossible o ed stop (labs.apart ed.ne i j _)
    (from_pair shield_sub hX) (from_entry hp B _) (from_pair shield_sub hY) (from_entry hq B _)
    (by simp [px]) (by simp [qy])
    (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ds,by simp [qx]⟩,
      disjoint_union_right.mpr ⟨by simp [py],by simp [Ne.symm pq]⟩⟩)

/-- Fixed levels use two padded opening colors and the remaining colors
of the unreserved test set. Unbounded levels allow ten extra bans. -/
def Admits (P : Color V D) (x w t : V) (H K N : Finset (Fin D))
    (g d : Fin D) (fixed : Bool) : Prop :=
  if fixed then FixedFlex P x w t H K N g d else Flexible P x w t H K g d 10

/-- Claim 8.1 at every choice of level, using the actual failure witness
from Section 6. R denotes I in that section, and I here is the inside
part of the (possibly padded) opening. -/
theorem claim_8_1 {fixed : Bool} {level : ℕ}
    (witness : P.witness L.x L.y L.z a e fixed (P.missing L.x) R level W)
    (eq : F = (P.missing L.x \ R) ∪ W)
    (sz : fixed = true → 11 ≤ R.card)
    (o : Opened P B L F I O a e b) (ed : RowPair P L I O g h)
    (labs : FourLabels g h l m)
    (ft : ∀ i, Admits P L.x L.w L.t (shield F I O a e) (insert e (insert a I)) (R \ I) g (l i) fixed)
    (fu : ∀ j, Admits P L.x L.w L.u (shield F I O a e) (insert e (insert a I)) (R \ I) h (m j) fixed) :
    False := by
  have stop : Stops P L.x L.y a e F := eq.symm ▸ level_stops rfl witness
  cases fixed with
  | false =>
    simp only [Admits, Bool.false_eq_true, if_false] at ft fu
    exact flexible_row o ed stop (show 4 ≤ 10 by decide)
      (labs.distinct false false) (labs.left false).2 (labs.right false).1
      (ft false) (.inr ⟨ft true, labs.left true⟩)
      (fu false) (.inr ⟨fu true, (labs.right true).2, (labs.right true).1⟩)
  | true =>
    simp only [Admits,if_true] at ft fu
    have hN : 9 ≤ (R \ I).card := by
      have u := sz rfl
      have v := o.stage.ic
      have q : R.card - I.card ≤ (R \ I).card := le_card_sdiff _ _
      omega
    exact fixed_row o ed stop hN labs ft fu

end
end V6.Row
