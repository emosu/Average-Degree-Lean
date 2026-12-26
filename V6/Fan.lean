import V6.FanDegree
import V6.FanLink

/-! Lemma 2.1 of V6. The proof only uses the given coloring of G-xy,
the impossibility of coloring G, and the degree bound on G. -/
namespace V6.Color
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y : V}

/-- The full-degree neighbors of y other than x in the graph with xy added. -/
def fullOthers (P : Color V D) (x y : V) : Finset V :=
  univ.filter (fun v => P.aug x y y v ∧ v ≠ x ∧ P.deg x y v = D)

/-- Vizing's adjacency lemma. Directly charge the colors missing at x and
one color missing at each deficient reached vertex to different spokes. -/
theorem adjacency (b : P.blocked x y) (hn : x ≠ y) (hb : ¬ P.adj x y)
    (hd : ∀ v, P.deg x y v ≤ D) :
    D - P.deg x y x + 1 ≤ (P.fullOthers x y).card := by
  obtain ⟨j, my⟩ := exists_miss_end hb (hd y)
  let F := univ.filter (fun v => P.reach x y v ∧ v ≠ x ∧ P.adj y v)
  let L := F.filter (fun v => P.deg x y v ≠ D)
  have fL {v} (hv : v ∈ L) : P.reach x y v ∧ v ≠ x ∧ P.adj y v :=
    (mem_filter.mp (mem_filter.mp hv).1).2
  have avail {v} (hv : v ∈ L) : ∃ i, P.miss v i := by
    have hz : 0 < (P.missing v).card := by
      rw [missing_card_other (fL hv).2.1 ((fL hv).1.ne hn)]
      exact Nat.sub_pos_of_lt (lt_of_le_of_ne (hd v) (mem_filter.mp hv).2)
    obtain ⟨i, hi⟩ := card_pos.mp hz
    exact ⟨i, mem_missing.mp hi⟩
  let f := fun v => if a : v ∈ L then (avail a).choose else j
  have hf {v} (hv : v ∈ L) : P.miss v (f v) := by
    simpa only [f, dif_pos hv] using (avail hv).choose_spec
  have hf_inj : Set.InjOn f ↑L := by
    intro z hz w hw h
    have e : P.miss z (f w) := h ▸ hf hz
    exact (fL hz).1.same (fL hw).1 b hn hb e (hf hw) my
  have hdj : Disjoint (P.missing x) (L.image f) := by
    apply disjoint_left.mpr
    intro c hc hc'
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hc'
    exact (fL hv).2.1 ((fL hv).1.same reach_start b hn hb (hf hv) (mem_missing.mp hc) my)
  let g := fun v => if a : P.adj y v then a.choose else j
  have hg {z i} (r : P.reach x y z) (m : P.miss z i) : i ∈ F.image g := by
    have a : P.sees y i := by
      by_contra t
      exact r.no_common b hn hb m t
    obtain ⟨v, he⟩ := a
    have e : P.adj y v := ⟨i, he⟩
    have vx : v ≠ x := by
      rintro rfl
      exact hb (adj_symm e)
    refine mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, r.extend m he, vx, e⟩, ?_⟩
    simp only [g, dif_pos e]
    exact P.uniq e.choose_spec he
  have sub : P.missing x ∪ L.image f ⊆ F.image g := by
    intro c hc
    rcases mem_union.mp hc with h | h
    · exact hg reach_start (mem_missing.mp h)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      exact hg (fL hv).1 (hf hv)
  have h1 := (card_le_card sub).trans card_image_le
  rw [card_union_of_disjoint hdj, card_image_of_injOn hf_inj, missing_card_start hb (hd x)] at h1
  have cov : F ⊆ L ∪ P.fullOthers x y := by
    intro v hv
    rcases (mem_filter.mp hv).2 with ⟨_, vx, e⟩
    apply mem_union.mpr
    by_cases h : P.deg x y v = D
    · exact .inr (mem_filter.mpr ⟨mem_univ _, .inl e, vx, h⟩)
    · exact .inl (mem_filter.mpr ⟨hv, h⟩)
  have h2 := (card_le_card cov).trans (card_union_le _ _)
  omega

/-- Lemma 2.1. In any fan, the center and each spoke have disjoint missing
sets, and different spokes have disjoint missing sets. Moreover, at least
p(x)+1 full-degree neighbors of y are distinct from x. -/
theorem fan {n : ℕ} {f : Fin (n+1) → V}
    (b : P.blocked x y) (hn : x ≠ y) (hb : ¬ P.adj x y)
    (hd : ∀ v, P.deg x y v ≤ D) (h : P.IsFan x y f) :
    (∀ a, Disjoint (P.missing y) (P.missing (f a))) ∧
    (∀ a b, a ≠ b → Disjoint (P.missing (f a)) (P.missing (f b))) ∧
    D - P.deg x y x + 1 ≤ (P.fullOthers x y).card := by
  obtain ⟨j, my⟩ := exists_miss_end hb (hd y)
  refine ⟨?_, ?_, adjacency b hn hb hd⟩
  · intro a
    apply disjoint_left.mpr
    intro i hy ha
    exact (h.reachable a).no_common b hn hb (mem_missing.mp ha) (mem_missing.mp hy)
  · intro a c hac
    apply disjoint_left.mpr
    intro i ha hc
    exact hac (h.nodup ((h.reachable a).same (h.reachable c) b hn hb
      (mem_missing.mp ha) (mem_missing.mp hc) my))

end
end V6.Color
