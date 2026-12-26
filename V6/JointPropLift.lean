import V6.JointProp
import V6.JointFourChange

/-! Lift one pair of disjoint offers. The second label is used only
to force the path. The propagated change pays for the first label
and its further colors, not for the second label. -/
namespace V6.Joint
open Color Graph Graph.Chain Finset Row
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D}
  {x y z t v : V} {i i' c δ δ' : Fin D} {H K J I L R B : Finset (Fin D)}
  {j n N l b : ℕ} {fixed : Bool}

theorem lift_pair (blank : P.Blank x y) (adj : P.adj x v) (tx : t ≠ x)
    (ty : t ≠ y) (vt : P.edge v t c) (m : Allowed P x y v fixed I l H)
    (ch : c ∉ H) (cx : c ∉ P.missing x)
    (ix : i ∈ P.missing x) (ix' : i' ∈ P.missing x) (ih : i ∉ H) (ih' : i' ∉ H)
    (md : P.miss t δ) (md' : P.miss t δ') (dh : δ ∉ H) (dh' : δ' ∉ H)
    (outside : fixed = true → δ ∉ P.missing x)
    (o : Offer P x t δ i fixed j n) (o' : Offer P x t δ' i' fixed j n)
    (sep : Disjoint ({i,δ} : Finset (Fin D)) {i',δ'})
    (db : δ ∉ B) (hn : H.card+B.card+j+5 ≤ n) :
    P.sees y c ∧ ∃ Q : Color V D, ∃ K : Finset (Fin D),
      Disjoint B K ∧ K.card ≤ j+1 ∧ (fixed = true → ∀ a ∈ K, a ∉ P.missing x) ∧
      Off P Q x (insert i (insert c K)) ∧ ∀ z, P.miss z c → Q.miss z i := by
  let U := insert c (H ∪ B)
  have sz : U.card + j + 4 ≤ n := by
    have a := card_union_le H B
    have b := card_insert_le c (H ∪ B)
    unfold U
    omega
  obtain ⟨Q,R,T,A,A',moves⟩ := offer_two o o' sep U sz
  have ca := disjoint_left.mp moves.avoid (mem_insert_self c (H ∪ B))
  have stop : Disjoint H (A ∪ A') ∧ Disjoint B (A ∪ A') :=
    disjoint_union_left.mp (disjoint_insert_left.mp moves.avoid).2
  obtain ⟨ha,ha'⟩ := disjoint_union_right.mp stop.1
  have ba := (disjoint_union_right.mp stop.2).1
  have ci : c ≠ i := by rintro rfl; exact cx ix
  have ci' : c ≠ i' := by rintro rfl; exact cx ix'
  have cd : c ≠ δ := by rintro rfl; exact md ⟨_,P.symm vt⟩
  have cd' : c ≠ δ' := by rintro rfl; exact md' ⟨_,P.symm vt⟩
  have na : c ∉ A := fun h => ca (mem_union_left _ h)
  have na' : c ∉ A' := fun h => ca (mem_union_right _ h)
  have cs : c ∉ insert i (insert δ A) := by simp [ci,cd,na]
  have cs' : c ∉ insert i' (insert δ' A') := by simp [ci',cd',na']
  obtain ⟨_,yc,off,prop⟩ := heavy_result blank adj tx ty vt m ch cx ix ix'
    moves.first (mem_insert_self _ _) cs (by simp [ih,dh,ha]) moves.miss₁
    moves.second (mem_insert_self _ _) cs' (by simp [ih',dh',ha']) moves.miss₂ moves.separate
  rw [insert_comm c i] at off
  refine ⟨not_not.mp yc,_,insert δ A,disjoint_insert_right.mpr ⟨db,ba⟩,
    (card_insert_le _ _).trans (Nat.succ_le_succ moves.small₁),?_,off,prop⟩
  intro f a h
  rcases mem_insert.mp h with rfl|u
  · exact outside f
  · exact moves.outside f a (mem_union_left _ u)

theorem inside_offer_stop (blank : P.Blank x y) (adj : P.adj x v) (tx : t ≠ x)
    (vt : P.edge v t c) (m : Allowed P x y v fixed I l H)
    (ch : c ∉ H) (cx : c ∈ P.missing x)
    (ix : i ∈ P.missing x) (ih : i ∉ H) (ic : i ≠ c) (md : P.miss t δ) (dh : δ ∉ H)
    (o : Offer P x t δ i fixed j n) (hn : H.card + 1 ≤ n) : False := by
  obtain ⟨Q,A,ds,_,_,off,mi⟩ := o (insert c H) ((card_insert_le _ _).trans hn)
  obtain ⟨ca,ha⟩ := disjoint_insert_left.mp ds
  have cd : c ≠ δ := by rintro rfl; exact md ⟨_,P.symm vt⟩
  exact inside_stop blank adj tx vt m ch cx ix off (mem_insert_self _ _)
    (by simp [ic.symm,cd,ca]) (by simp [ih,dh,ha]) mi

end
end V6.Joint
