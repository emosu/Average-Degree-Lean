import V6.RowMove

namespace V6.Row
open Color Finset
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ}

def LimitedPlus (P : Color V D) (x y v : V) (F : Finset (Fin D)) (a e : Fin D) : Prop :=
  ∃ I O : Finset (Fin D), I ⊆ P.missing x ∧ Disjoint O (P.missing x) ∧
    Disjoint I F ∧ Disjoint O F ∧ I.card ≤ 8 ∧ O.card ≤ 11 ∧
    a ∈ O ∧ e ∈ O ∧ P.Moves x y v (I ∪ O)ᶜ

structure Opened (P B : Color V D) (L : Sites V) (F I O : Finset (Fin D))
    (a e b : Fin D) : Prop where
  blank : P.Blank L.x L.y
  ha : a ∉ F
  he : e ∉ F
  my : P.miss L.y e
  stage : Stage P B L.x (P.missing L.x) F I O 2 3
  ma : B.edge L.y L.z a
  me : B.miss L.y e
  mb : B.edge L.z L.w b
  kb : b ∈ insert e (insert a I)

def shield (F I O : Finset (Fin D)) (a e : Fin D) := insert e (insert a (F ∪ (I ∪ O)))

def Full (P : Color V D) (x w t : V) (H K S T : Finset (Fin D)) : Prop :=
  ∃ Q : Color V D, Stage P Q x (P.missing x) H S T 2 2 ∧
   (∃ c ∈ K ∪ S, Q.edge w t c) ∧ ∃ m ∈ S, Q.miss t m

def Single (P B : Color V D) (x t : V) (d : Fin D) (H K S T : Finset (Fin D)) : Prop :=
  ∃ Q : Color V D, Stage P Q x (P.missing x) H S T 1 1 ∧
    ((∃ m ∈ S, Q.miss t m) ∨ (d ∈ K ∧ B.miss t d))

end
end V6.Row
