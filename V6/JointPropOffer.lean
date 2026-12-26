import V6.JointPropLift
import V6.JointIncidence

/-! Rich targets on a heavy color furnish offers at every vertex
originally missing that color, in both ranges of the root degree. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D}
  {x y z t v : V} {i i' c δ δ' : Fin D} {H K J I L R B : Finset (Fin D)}
  {j n N l b : ℕ} {fixed : Bool}

omit [Fintype V] in
private theorem rich_label
    (hi : i ∈ rich L R (fun d => targets P x t d R fixed j n) b)
    (small : B.card ≤ b) :
    ∃ d ∈ L, d ∉ B ∧ Offer P x t d i fixed j n := by
  let S := support L (fun d => targets P x t d R fixed j n) i
  have many : b < S.card := (mem_filter.mp hi).2
  obtain ⟨d,hd,nd⟩ := not_subset.mp
    (show ¬ S ⊆ B from fun u => (not_le.mpr many) ((card_le_card u).trans small))
  obtain ⟨hl,ht⟩ := mem_filter.mp hd
  exact ⟨d,hl,nd,(mem_filter.mp ht).2.2⟩

theorem promote (blank : P.Blank x y) (adj : P.adj x v) (tx : t ≠ x) (ty : t ≠ y)
    (vt : P.edge v t c) (m : Allowed P x y v fixed I l H) (ch : c ∉ H)
    (cx : c ∉ P.missing x) (sub : R ⊆ P.missing x) (labels : L ⊆ P.missing t)
    (avoid : Disjoint H L) (out : fixed = true → ∀ d ∈ L, d ∉ P.missing x)
    (hb : N+6 ≤ b) (hn : H.card+N+j+12 ≤ n)
    (many : 2 ≤ (rich L R (fun d => targets P x t d R fixed j n) b \ H).card)
    (hi : i ∈ rich L R (fun d => targets P x t d R fixed j n) b \ H) :
    P.sees y c ∧ ∀ z, P.miss z c → Offer P x z c i fixed (j+1) N := by
  let U := rich L R (fun d => targets P x t d R fixed j n) b \ H
  have large : 1 < U.card := many
  obtain ⟨i',hi',ne⟩ := not_subset.mp
    (show ¬ U ⊆ {i} from fun u => by
      have b := card_le_card u
      rw [card_singleton] at b
      exact not_le.mpr large b)
  have ii : i ≠ i' := fun h => ne (mem_singleton.mpr h.symm)
  obtain ⟨ri,ih⟩ := mem_sdiff.mp hi
  obtain ⟨ri',ih'⟩ := mem_sdiff.mp hi'
  have ix := sub (mem_filter.mp ri).1
  have ix' := sub (mem_filter.mp ri').1
  have select (B : Finset (Fin D)) (small : B.card ≤ N) :
      P.sees y c ∧ ∃ Q : Color V D, ∃ K : Finset (Fin D),
        Disjoint B K ∧ K.card ≤ j+1 ∧ (fixed = true → ∀ a ∈ K, a ∉ P.missing x) ∧
        Off P Q x (insert i (insert c K)) ∧ ∀ z, P.miss z c → Q.miss z i := by
    have one := card_insert_le i' B
    have two := card_insert_le i (insert i' B)
    obtain ⟨d,dl,db,o⟩ := rich_label (B := insert i (insert i' B)) ri (by omega)
    have three := card_insert_le d (insert i (insert i' B))
    obtain ⟨d',dl',db',o'⟩ := rich_label (B := insert d (insert i (insert i' B))) ri' (by omega)
    simp only [mem_insert,not_or] at db db'
    have sep : Disjoint ({i,d} : Finset (Fin D)) {i',d'} := by
      simp [ii.symm,db'.2.1,Ne.symm db.2.1,db'.1]
    exact lift_pair blank adj tx ty vt m ch cx ix ix' ih ih'
      (mem_missing.mp (labels dl)) (mem_missing.mp (labels dl'))
      (disjoint_right.mp avoid dl) (disjoint_right.mp avoid dl')
      (fun f => out f d dl) o o' sep db.2.2 (by omega)
  refine ⟨(select ∅ (by simp)).1,?_⟩
  intro z mz B small
  obtain ⟨Q,K,ds,k,fo,off,prop⟩ := (select B small).2
  exact ⟨Q,K,ds,k,fo,off,prop z mz⟩

end
end V6.Joint
