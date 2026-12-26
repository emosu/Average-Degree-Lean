import V6.FanRotate
import V6.Endpoint

/-! All fan vertices missing the same color have to lie on one path. -/
namespace V6.Color
open scoped Classical

variable {V : Type} {D : ℕ} {P : Color V D} {x y z u v w : V} {i j : Fin D}

private theorem Route.after_swap {s} (r : P.Route x y z s)
    (b : P.blocked x y) (hn : x ≠ y) (hb : ¬ P.adj x y)
    (my : P.miss y j) (hu : ¬P.link i j u y) :
    (P.change i j u).reach x y z := by
  induction r with
  | start => exact reach_start
  | @extend z w t c _ m e _ ih =>
    have b' : (P.change i j u).blocked x y := b.transport (fun _ _ => change_adj)
    have hb' : ¬(P.change i j u).adj x y := fun a => hb (change_adj.mp a)
    have my' : (P.change i j u).miss y j := by
      rwa [change_miss, if_neg hu]
    refine ih.extend (i := c) ?_ ?_
    · rw [change_miss]
      by_cases hz : P.link i j u z
      · rw [if_pos hz]
        have hi : c ≠ i := by
          rintro rfl
          apply ih.no_common b' hn hb' _ my'
          rwa [change_miss, if_pos hz, Equiv.swap_apply_right]
        have hj : c ≠ j := by
          rintro rfl
          exact my ⟨_, e⟩
        rwa [Equiv.swap_apply_of_ne_of_ne hi hj]
      · rwa [if_neg hz]
    · rwa [change_edge, if_neg hu]

/-- If a spoke reached by the fan misses i, the (i,j)-chain connects
its outer endpoint to the center for every j missing at the center. -/
theorem reach.link (r : P.reach x y z)
    (b : P.blocked x y) (hn : x ≠ y) (hb : ¬ P.adj x y)
    (mz : P.miss z i) (my : P.miss y j) : P.link i j z y := by
  by_contra hu
  obtain ⟨s, h⟩ := r
  have q := h.after_swap b hn hb my hu
  have b' : (P.change i j z).blocked x y := b.transport (fun _ _ => change_adj)
  apply q.no_common (i := j) b' hn (fun a => hb (change_adj.mp a))
  · rwa [change_miss, if_pos (show P.link i j z z from .refl), Equiv.swap_apply_right]
  · rwa [change_miss, if_neg hu]

theorem reach.ne (r : P.reach x y z) (hn : x ≠ y) : z ≠ y :=
  r.choose_spec.ne hn

theorem reach.same [Fintype V] (rz : P.reach x y z) (rw : P.reach x y w)
    (b : P.blocked x y) (hn : x ≠ y) (hb : ¬ P.adj x y)
    (mz : P.miss z i) (mw : P.miss w i) (my : P.miss y j) : z = w := by
  have hij : i ≠ j := by
    rintro rfl
    exact rz.no_common b hn hb mz my
  exact (third hij (rw.ne hn).symm (.inr my) (.inl mw) (.inl mz)
    (link_symm (rw.link b hn hb mw my)) (link_symm (rz.link b hn hb mz my))).resolve_left
      (rz.ne hn)

/-- The list definition in Section 2, with the first spoke x written separately
and the remaining ones indexed by an initial segment. -/
structure IsFan (P : Color V D) (x y : V) {n : ℕ} (f : Fin (n+1) → V) : Prop where
  first : f 0 = x
  nodup : Function.Injective f
  prior : ∀ a, a ≠ 0 → ∃ b, b < a ∧ ∃ i, P.edge y (f a) i ∧ P.miss (f b) i

theorem IsFan.reachable {n : ℕ} {f : Fin (n+1) → V} (h : P.IsFan x y f)
    (a : Fin (n+1)) : P.reach x y (f a) := by
  by_cases ha : a = 0
  · rw [ha, h.first]
    exact reach_start
  obtain ⟨b, hba, c, e, m⟩ := h.prior a ha
  exact (h.reachable b).extend m e
termination_by a.val

end V6.Color
