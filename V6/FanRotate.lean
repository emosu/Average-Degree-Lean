import V6.Color

/-! A fan is treated by reachability under the rule that attaches its next edge.
The rotation below actually constructs a new coloring at each reachable vertex. -/

namespace V6.Color

variable {V : Type} {D : ℕ} {P Q : Color V D} {x y z u v w : V} {i j c : Fin D}

/-- Delete one edge. -/
def cut (P : Color V D) (y w : V) : Color V D where
  edge u v c := P.edge u v c ∧ ¬ (u = y ∧ v = w ∨ v = y ∧ u = w)
  symm := by
    rintro u v c ⟨h, n⟩
    exact ⟨P.symm h, fun t => n t.symm⟩
  loop := fun h => P.loop h.1
  det := fun h g => P.det h.1 g.1
  uniq := fun h g => P.uniq h.1 g.1

theorem cut_adj : (P.cut y w).adj u v ↔ P.adj u v ∧ ¬ (u = y ∧ v = w ∨ v = y ∧ u = w) := by
  constructor
  · rintro ⟨a, h, n⟩
    exact ⟨⟨a, h⟩, n⟩
  · rintro ⟨⟨a, h⟩, n⟩
    exact ⟨a, h, n⟩

theorem cut_miss (e : P.edge y w i) : (P.cut y w).miss y i := by
  rintro ⟨v, h, n⟩
  exact n (.inl ⟨rfl, P.det h e⟩)

/-- A simple sequence of fan edges. The predicate records the vertices used,
excluding the center. -/
inductive Route (P : Color V D) (x y : V) : V → (V → Prop) → Prop
  | start : Route P x y x (fun v => v = x)
  | extend {z w s i} : Route P x y z s → P.miss z i → P.edge y w i → ¬s w →
      Route P x y w (fun v => s v ∨ v = w)

def reach (P : Color V D) (x y z : V) : Prop := ∃ s, P.Route x y z s

theorem reach_start : P.reach x y x := ⟨_, .start⟩

theorem Route.mem {s} (r : P.Route x y z s) : s z := by
  cases r with
  | start => rfl
  | extend => exact .inr rfl

theorem Route.prefixReach {s} (r : P.Route x y z s) : ∀ v, s v → P.reach x y v := by
  induction r with
  | start =>
    rintro v rfl
    exact reach_start
  | extend h a b d ih =>
    rintro v (hv | rfl)
    · exact ih _ hv
    · exact ⟨_, .extend h a b d⟩

theorem reach.extend (r : P.reach x y z) (m : P.miss z i) (e : P.edge y w i) :
    P.reach x y w := by
  obtain ⟨s, h⟩ := r
  by_cases hs : s w
  · exact h.prefixReach w hs
  · exact ⟨_, .extend h m e hs⟩

theorem Route.ne {s} (r : P.Route x y z s) (hn : x ≠ y) : z ≠ y := by
  cases r with
  | start => exact hn
  | extend _ _ e _ => exact (adj_ne ⟨_, e⟩).symm

/-- Invariant with the blank at yz. -/
structure Rotation (P Q : Color V D) (x y z : V) (s : V → Prop) : Prop where
  blocked : Q.blocked z y
  blank : ¬Q.adj z y
  away : ∀ {u v a}, u ≠ y → v ≠ y → Q.edge u v a → P.edge u v a
  center : ∀ {a}, P.miss y a → Q.miss y a
  fresh : ∀ {v a}, ¬s v → P.edge y v a → Q.edge y v a

theorem Rotation.miss {s} (h : Rotation P Q x y z s) (hzy : z ≠ y)
    (m : P.miss z i) : Q.miss z i := by
  rintro ⟨v, e⟩
  by_cases hv : v = y
  · subst v
    exact h.blank ⟨_, e⟩
  · exact m ⟨_, h.away hzy hv e⟩

theorem Rotation.step {s} (h : Rotation P Q x y z s) (hzy : z ≠ y)
    (m : P.miss z i) (e : P.edge y w i) (hw : ¬ s w) :
    ∃ R, Rotation P R x y w (fun v => s v ∨ v = w) := by
  have eq := h.fresh hw e
  have hwz : w ≠ z := by
    rintro rfl
    exact m ⟨_, P.symm e⟩
  have hyw := adj_ne (P := P) (u := y) (v := w) ⟨_, e⟩
  have n : ¬ (Q.cut y w).adj z y := fun a => h.blank (cut_adj.mp a).1
  have mz : (Q.cut y w).miss z i := by
    rintro ⟨v, f, _⟩
    exact h.miss hzy m ⟨v, f⟩
  let R := fill hzy n mz (cut_miss eq)
  have ha (u v) : R.adj u v ↔ (Q.adj u v ∧ ¬ (u = y ∧ v = w ∨ v = y ∧ u = w)) ∨
      u = z ∧ v = y ∨ v = z ∧ u = y := by
    rw [show R.adj u v ↔ _ from fill_adj hzy n mz (cut_miss eq), aug, cut_adj]
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    apply h.blocked T
    intro u v
    rw [hT, aug, ha, aug]
    constructor
    · rintro ((⟨a, _⟩ | a) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .inl a
      · exact .inr a
      · exact .inl ⟨_, Q.symm eq⟩
      · exact .inl ⟨_, eq⟩
    · rintro (a | a)
      · by_cases b : u = y ∧ v = w ∨ v = y ∧ u = w
        · rcases b with b | b
          · exact .inr (.inr b.symm)
          · exact .inr (.inl b.symm)
        · exact .inl (.inl ⟨a, b⟩)
      · exact .inl (.inr a)
  · rw [ha]
    rintro (⟨_, h'⟩ | ⟨a, _⟩ | ⟨a, _⟩)
    · exact h' (.inr ⟨rfl, rfl⟩)
    · exact hwz a
    · exact hzy a.symm
  · rintro u v a hu hv (⟨b, _⟩ | ⟨(⟨_, f⟩ | ⟨_, f⟩), _⟩)
    · exact h.away hu hv b
    · exact (hv f).elim
    · exact (hu f).elim
  · rintro a ma ⟨v, ⟨b, _⟩ | ⟨_, rfl⟩⟩
    · exact h.center ma ⟨_, b⟩
    · exact ma ⟨_, e⟩
  · intro v a hv f
    refine .inl ⟨h.fresh (fun b => hv (.inl b)) f, ?_⟩
    rintro (⟨_, hvw⟩ | ⟨_, hyw'⟩)
    · exact hv (.inr hvw)
    · exact hyw hyw'

theorem Route.rotate {s} (r : P.Route x y z s) (b : P.blocked x y)
    (hn : x ≠ y) (hb : ¬P.adj x y) : ∃ Q, Rotation P Q x y z s := by
  induction r with
  | start => exact ⟨P, b, hb, fun _ _ e => e, fun m => m, fun _ e => e⟩
  | extend h a c d ih =>
    obtain ⟨Q, hQ⟩ := ih
    exact hQ.step (h.ne hn) a c d

theorem reach.no_common (r : P.reach x y z) (b : P.blocked x y) (hn : x ≠ y)
    (hb : ¬P.adj x y) (m : P.miss z i) (my : P.miss y i) : False := by
  obtain ⟨s, h⟩ := r
  obtain ⟨Q, hQ⟩ := h.rotate b hn hb
  exact hQ.blocked.disj (h.ne hn) hQ.blank (hQ.miss (h.ne hn) m) (hQ.center my)

end V6.Color
