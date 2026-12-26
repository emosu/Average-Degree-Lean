import V6.Color
import Mathlib.Logic.Equiv.Basic

namespace V6.Color
open Relation
open scoped Classical
noncomputable section
variable {V : Type} {D : ℕ} {P : Color V D} {x y z u v : V} {i j c : Fin D}

theorem pair_symm (h : P.pair i j x y) : P.pair i j y x :=
  h.imp (fun h => P.symm h) (fun h => P.symm h)

theorem link_symm (h : P.link i j x y) : P.link i j y x :=
  ReflTransGen.symmetric (fun _ _ => pair_symm) h

theorem link_flip : P.link i j x y ↔ P.link j i x y :=
  ⟨ReflTransGen.mono (fun _ _ h => Or.symm h), ReflTransGen.mono (fun _ _ h => Or.symm h)⟩

theorem sameSide (h : P.pair i j u v) : P.link i j x u ↔ P.link i j x v :=
  ⟨fun a => a.tail h, fun b => b.tail (pair_symm h)⟩

/-- Simultaneous interchange on an arbitrary union of two-colour components. -/
def repaint (P : Color V D) (i j : Fin D) (S : V → Prop)
    (hS : ∀ {u v}, P.pair i j u v → (S u ↔ S v)) : Color V D where
  edge u v c := P.edge u v (if S u then Equiv.swap i j c else c)
  symm := by
    intro u v c h
    by_cases hs : S u ↔ S v
    · rw [← hs]
      exact P.symm h
    have hn : ¬ P.pair i j u v := fun a => hs (hS a)
    by_cases hc : c = i ∨ c = j
    · exfalso
      apply hn
      rcases hc with rfl | rfl <;> split at h <;> try simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
    · push_neg at hc
      simp only [Equiv.swap_apply_of_ne_of_ne hc.1 hc.2, ite_self] at h ⊢
      exact P.symm h
  loop := fun h => P.loop h
  det := fun h k => P.det h k
  uniq := by
    intro u v c d a b
    have eq := P.uniq a b
    split at eq
    · exact (Equiv.swap i j).injective eq
    · exact eq

variable {S : V → Prop} {hS : ∀ {u v}, P.pair i j u v → (S u ↔ S v)}

theorem repaint_adj : (P.repaint i j S hS).adj u v ↔ P.adj u v := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_,h⟩
  · rintro ⟨c,h⟩
    refine ⟨if S u then Equiv.swap i j c else c, ?_⟩
    by_cases s : S u <;> simpa [repaint, s]

theorem repaint_miss : (P.repaint i j S hS).miss u c ↔
    P.miss u (if S u then Equiv.swap i j c else c) := Iff.rfl

theorem repaint_pair : (P.repaint i j S hS).pair i j u v ↔ P.pair i j u v := by
  by_cases s : S u <;> simp [pair, repaint, s, or_comm]

theorem repaint_link : (P.repaint i j S hS).link i j u v ↔ P.link i j u v :=
  ⟨ReflTransGen.mono (fun _ _ => repaint_pair.mp), ReflTransGen.mono (fun _ _ => repaint_pair.mpr)⟩

def change (P : Color V D) (i j : Fin D) (x : V) : Color V D :=
  P.repaint i j (P.link i j x) (fun h => sameSide h)

theorem change_edge : (P.change i j x).edge u v c ↔
    P.edge u v (if P.link i j x u then Equiv.swap i j c else c) := Iff.rfl

theorem change_adj : (P.change i j x).adj u v ↔ P.adj u v := repaint_adj

theorem change_miss : (P.change i j x).miss u c ↔
    P.miss u (if P.link i j x u then Equiv.swap i j c else c) := Iff.rfl

theorem blocked.transport {Q : Color V D} (h : P.blocked x y)
    (ha : ∀ u v, Q.adj u v ↔ P.adj u v) : Q.blocked x y :=
  fun R hr => h R (by intro u v; rw [hr]; simp only [aug, ha])

theorem blocked.linked (h : P.blocked x y) (hne : x ≠ y) (hn : ¬ P.adj x y)
    (hi : P.miss x i) (hj : P.miss y j) : P.link i j x y := by
  by_contra n
  have h' : (P.change i j x).blocked x y := h.transport (fun _ _ => change_adj)
  apply h'.disj (i := j) hne (fun a => hn (change_adj.mp a))
  · rw [change_miss, if_pos (show P.link i j x x from .refl), Equiv.swap_apply_right]
    exact hi
  · rw [change_miss, if_neg n]
    exact hj

end
end V6.Color
