import V6.FailSelectLabels

/-! The large terminals X of a row. Retention is universal over
the openings avoiding the last color, with padding in the fixed case. -/
namespace V6.FailSelect
open Color Row Row.Retain Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {V : Type} {D l : ℕ} {P B : Color V D} {x y z w t u : V}
  {a e β g h d r : Fin D} {I O R W Q : Finset (Fin D)} {fixed : Bool} {X : Finset V}


def Survive (P : Color V D) (x y z w t : V) (a e β : Fin D) (fixed : Bool)
    (R W : Finset (Fin D)) (g : Fin D) :=
  ∀ B I O, opening P B x y z w a e R W I O → padOK fixed I → g ∉ I ∪ O →
    5 ≤ (flex P x w t a e β fixed R W I O g).card

def retained (P : Color V D) (x y z w : V) (a e β : Fin D) (fixed : Bool)
    (R W : Finset (Fin D)) (X : Finset V) :=
  univ.filter fun g => ∃ t ∈ X, Terminal P x y z w t (excluded P x a e fixed W) g ∧
    Survive P x y z w t a e β fixed R W g

theorem mem_retained : g ∈ retained P x y z w a e β fixed R W X ↔
    ∃ t ∈ X, Terminal P x y z w t (excluded P x a e fixed W) g ∧
      Survive P x y z w t a e β fixed R W g := by simp [retained]

theorem discarded (ht : t ∈ X) (t₀ : Terminal P x y z w t (excluded P x a e fixed W) g)
    (n : g ∉ retained P x y z w a e β fixed R W X) :
    ∃ B I O, opening P B x y z w a e R W I O ∧ padOK fixed I ∧ g ∉ I ∪ O ∧
      (P.missing t).card ≤ (charges P x w t a e β fixed R W I O g).card +
        (excluded P x a e fixed W).card + 10 := by
  have ns : ¬ Survive P x y z w t a e β fixed R W g :=
    fun s => n (mem_retained.mpr ⟨t,ht,t₀,s⟩)
  unfold Survive at ns
  push_neg at ns
  obtain ⟨B,I,O,op,pd,ng,c⟩ := ns
  refine ⟨B,I,O,op,pd,ng,?_⟩
  have u := charges_cover P x w t a e β fixed R W I O g
  have v : (P.missing t ∩ omissions P x a e β fixed W I O).card ≤
      (excluded P x a e fixed W).card+6 :=
    (card_le_card inter_subset_right).trans (omit_count op β fixed)
  omega

structure Selected (P : Color V D) (x y z w : V) (a e β : Fin D) (fixed : Bool)
    (R W : Finset (Fin D)) (X : Finset V) (Q : Finset (Fin D)) : Prop where
  sub : Q ⊆ retained P x y z w a e β fixed R W X
  size : Q.card ≤ 2
  initial : Ready P x e β → Q.card ≤ 1
  full : ∀ g ∈ retained P x y z w a e β fixed R W X, g ∉ Q → Q.card = 2
  blocked : ∀ g ∈ retained P x y z w a e β fixed R W X, g ∉ Q →
    ∀ B I O, opening P B x y z w a e R W I O → ¬ Disjoint Q (I ∪ O)

namespace Base
variable (s : Base P x y z w a e β fixed R W l)
include s

theorem ne_beta (hg : g ∈ retained P x y z w a e β fixed R W X) : g ≠ β := by
  obtain ⟨_,_,t₀,_⟩ := mem_retained.mp hg
  rintro rfl
  exact t₀.zt (P.det (P.symm s.zw) t₀.edge)

variable [Fintype V]

theorem unique (op : opening P B x y z w a e R W I O)
    (hg : g ∈ retained P x y z w a e β fixed R W X)
    (hh : h ∈ retained P x y z w a e β fixed R W X)
    (ng : g ∉ I ∪ O) (nh : h ∉ I ∪ O) : g = h := by
  by_contra neq
  have dis : Disjoint ({g,h} : Finset (Fin D)) (I ∪ O) := disjoint_insert_left.mpr ⟨ng,disjoint_singleton_left.mpr nh⟩
  obtain ⟨J,_,op',pd,dj⟩ := s.pad op card_le_two dis
  simp only [disjoint_insert_left,disjoint_singleton_left] at dj
  obtain ⟨t,_,t₀,st⟩ := mem_retained.mp hg
  obtain ⟨u,_,u₀,su⟩ := mem_retained.mp hh
  obtain ⟨p,pt,ph⟩ := pair_avoiding (S:={h}) (st B J O op' pd dj.1) (by simp)
  obtain ⟨q,qu,qg⟩ := pair_avoiding (S:={g,p true,p false}) (su B J O op' pd dj.2) card_le_three
  simp only [mem_singleton,mem_insert,not_or] at ph qg
  exact s.impossible op' t₀ u₀ dj.1 dj.2 neq pt qu ph (fun i => (qg i).1)
    (fun i j => by cases i; exact Ne.symm (qg j).2.2; exact Ne.symm (qg j).2.1)

theorem ready_size (rd : Ready P x e β) (X : Finset V) :
    (retained P x y z w a e β fixed R W X).card ≤ 1 := by
  have avoid (c) (hc : c ∈ retained P x y z w a e β fixed R W X) :
      c ∉ initial e β ∪ ∅ := by
    unfold initial
    split <;> simp [s.ne_beta hc]
  exact card_le_one.mpr fun g hg h hh => s.unique (s.ready_admit rd) hg hh (avoid g hg) (avoid h hh)

theorem row_choice (X : Finset V) :
    ∃ Q, Selected P x y z w a e β fixed R W X Q := by
  obtain ⟨Q,p⟩ := first_two (retained P x y z w a e β fixed R W X) (P.missing x) a e
  refine ⟨Q,p.sub,p.size,fun rd => (card_le_card p.sub).trans (s.ready_size rd X),
    fun _ => p.two,?_⟩
  intro g hg ng B I O op dis
  obtain ⟨c,d,hc,hd,ne⟩ := one_lt_card_iff.mp (show 1 < Q.card by rw [p.two hg ng]; decide)
  exact ne (s.unique op (p.sub hc) (p.sub hd) (disjoint_left.mp dis hc)
    (disjoint_left.mp dis hd))

end Base
end
end V6.FailSelect
