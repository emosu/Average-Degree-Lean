import V6.Endpoint
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets

namespace V6.Color
open Relation
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {x y u v : V} {i j c : Fin D}

theorem same_edges {Q : Color V D} (h : ∀ u v c, P.edge u v c ↔ Q.edge u v c) : P = Q := by
  have hh : P.edge = Q.edge := funext fun u => funext fun v => funext fun c => propext (h u v c)
  cases P; cases Q; congr

instance [Fintype V] : Finite (Color V D) := by
  apply Finite.of_injective (fun P : Color V D => P.edge)
  intro P Q h
  exact same_edges (by intro u v c; rw [show P.edge = Q.edge from h])

/-- All two-colour components except the component through x. -/
def sweep (P : Color V D) (x : V) (i j : Fin D) : Color V D :=
  P.repaint i j (fun u => ¬ P.link i j x u) (fun h => not_congr (sameSide h))

theorem sweep_adj : (P.sweep x i j).adj u v ↔ P.adj u v := by unfold sweep; apply repaint_adj; exact fun h => not_congr (sameSide h)

theorem sweep_edge : (P.sweep x i j).edge u v c ↔
    P.edge u v (if ¬ P.link i j x u then Equiv.swap i j c else c) := by
  unfold sweep
  by_cases hl : P.link i j x u <;> simp [repaint, miss, sees, hl]

theorem sweep_miss : (P.sweep x i j).miss u c ↔
    P.miss u (if ¬ P.link i j x u then Equiv.swap i j c else c) := by
  unfold sweep
  by_cases hl : P.link i j x u <;> simp [repaint, miss, sees, hl]

theorem sweep_link : (P.sweep x i j).link i j u v ↔ P.link i j u v := by unfold sweep; apply repaint_link; exact fun h => not_congr (sameSide h)

theorem sweep_twice : (P.sweep x i j).sweep x i j = P := by
  apply same_edges
  intro u v c
  rw [sweep_edge, sweep_edge, sweep_link]
  by_cases hu : P.link i j x u <;> simp [hu]

theorem sweep_at_x : (P.sweep x i j).miss x c ↔ P.miss x c := by
  rw [sweep_miss, if_neg (not_not.mpr (show P.link i j x x from .refl))]

theorem sweep_fixed (ha : c ≠ i) (hb : c ≠ j) :
    (P.sweep x i j).edge u v c ↔ P.edge u v c := by
  rw [sweep_edge, Equiv.swap_apply_of_ne_of_ne ha hb, ite_self]

theorem sweep_at_y (h : P.blocked x y) (hne : x ≠ y) (hn : ¬ P.adj x y)
    (hi : P.miss x i) : (P.sweep x i j).miss y c ↔ P.miss y c := by
  rw [sweep_miss]
  split
  · rename_i hu
    have hj : ¬ P.miss y j := fun hm => hu (h.linked hne hn hi hm)
    have hi' : ¬ P.miss y i := h.disj hne hn hi
    by_cases h1 : c = i
    · simp [h1, hi', hj]
    by_cases h2 : c = j
    · simp [h2, hi', hj]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rfl

/-- A blank that cannot be filled even after complete recolouring. -/
structure Blank (P : Color V D) (x y : V) : Prop where
  ne : x ≠ y
  empty : ¬ P.adj x y
  block : P.blocked x y

theorem Blank.transfer {Q : Color V D} (h : Blank P x y) (ha : ∀ u v, Q.adj u v ↔ P.adj u v) :
    Blank Q x y :=
  ⟨h.ne, fun e => h.empty ((ha x y).mp e), h.block.transport ha⟩

/-- All colorings of the same deleted graph realizing the prescribed missing sets. -/
def Space (P : Color V D) (x y : V) :=
  {Q : Color V D // (∀ u v, Q.adj u v ↔ P.adj u v) ∧
    (∀ c, Q.miss x c ↔ P.miss x c) ∧ (∀ c, Q.miss y c ↔ P.miss y c)}

instance : Nonempty (Space P x y) :=
  ⟨⟨P,fun _ _ => Iff.rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩⟩

instance [Fintype V] : Fintype (Space P x y) := by
  unfold Space
  exact Fintype.ofFinite _

def step (h : Blank P x y) (hi : P.miss x i) (j : Fin D) (Q : Space P x y) : Space P x y :=
  ⟨Q.val.sweep x i j, fun u v => sweep_adj.trans (Q.property.1 u v),
    fun c => sweep_at_x.trans (Q.property.2.1 c),
    fun c => (sweep_at_y (h.block.transport Q.property.1) h.ne
      (fun a => h.empty ((Q.property.1 x y).mp a)) ((Q.property.2.1 i).mpr hi)).trans
        (Q.property.2.2 c)⟩

theorem step_inv (h : Blank P x y) (hi : P.miss x i) (j : Fin D) :
    Function.Involutive (step h hi j) := fun _ => Subtype.ext sweep_twice

def perm (h : Blank P x y) (hi : P.miss x i) (j : Fin D) : Equiv.Perm (Space P x y) :=
  ⟨step h hi j, step h hi j, step_inv h hi j, step_inv h hi j⟩

end
end V6.Color
