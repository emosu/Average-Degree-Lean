import V6.JointFourListed

/-! The complete edge count for a single outside color. The selection
of one orientation and one missing label per edge is internal. -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t u : V}
    {c δ ε : Fin D} {I R : Finset (Fin D)} {E : Finset (V × V)}
    {K L : V × V → Finset (Fin D)} {p q : V × V} {fixed : Bool} {j n b r l : ℕ}

theorem all_edges (h : P.Blank x y) (hd : ∀ z, P.deg x y z ≤ D)
    (cc : ¬ P.miss x c) (a : Room P x I R fixed l b r n)
    (budget : 2*b+j+10 ≤ n)
    (all : ∀ p ∈ E, Listed P x y c I R fixed l j n r p (K p) (L p)) :
    E.card ≤ 6*(2*b+1) := by
  let A := orient E
  let label (p : V × V) := if hp : p ∈ E then (all p hp).labels.choose else c
  have sub : A ⊆ E := filter_subset _ _
  have m (p) (hp : p ∈ A) : label p ∈ L p := by
    rw [show label p = (all p (sub hp)).labels.choose from dif_pos (sub hp)]
    exact (all p (sub hp)).labels.choose_spec
  have side (p) (hp : p ∈ A) :=
    all p (sub hp)
  have edge (p) (hp : p ∈ A) : P.edge p.1 p.2 c ∧ p.2 ≠ x ∧ P.miss p.2 (label p) ∧
      P.Moves x y p.1 (K p)ᶜ ∧ c ∉ K p ∧ label p ∉ K p ∧
      (R ∩ K p).card ≤ if fixed then 0 else b := by
    have f := side p hp
    exact ⟨f.edge,f.tx,f.missing _ (m p hp),f.move.move,f.avoid,f.fresh _ (m p hp),
      a.four_used (K:=K) (p:=p) f.move⟩
  have pair (p) (hp : p ∈ A) (q) (hq : q ∈ A) (diff : label p ≠ label q) :
      label q ∈ K p ∨ label p ∈ K q := by
    have ne : p ≠ q := fun eq => diff (congrArg label eq)
    have nr : (p.2,p.1) ≠ q := fun eq => orient_prop E p hp (eq.symm ▸ hq)
    exact Listed.opposite h hd cc a budget (side p hp) (side q hq)
      ne nr (m p hp) (m q hq) diff
  obtain ⟨cnt,sz⟩ := edge_count h hd cc (orient_prop E) a.sub a.four_slots edge
    (fun p hp => a.cap (side p hp).move) pair
  have dir := directed_bound sz (A:=E) fun p hp =>
    orient_all E p hp (adj_ne ⟨_,(all p hp).edge⟩)
  exact dir.trans (Nat.mul_le_mul_left _ cnt)

theorem heavy_pair (h : P.Blank x y) (hd : ∀ z, P.deg x y z ≤ D)
    (cc : ¬ P.miss x c) (a : Room P x I R fixed l b r n)
    (budget : 2*b+j+10 ≤ n)
    (all : ∀ p ∈ E, Listed P x y c I R fixed l j n r p (K p) (L p))
    (hp : p ∈ E) (hq : q ∈ E)
    (high : b+1 < (L p).card) (high' : b+1 < (L q).card) :
    p = q ∨ (p.2,p.1) = q := by
  by_contra no
  obtain ⟨ne,nr⟩ := not_or.mp no
  have sk := a.cap (all p hp).move
  have sh := a.cap (all q hq).move
  have neg : ¬ L p ⊆ K q := fun sub => by have := card_le_card sub; omega
  obtain ⟨δ,md,dh⟩ := not_subset.mp neg
  have sub : L q ⊆ insert δ (K p) := by
    intro ε me
    by_cases eq : ε=δ
    · exact mem_insert.mpr (.inl eq)
    have r := Listed.opposite h hd cc a budget (all p hp) (all q hq) ne nr md me (Ne.symm eq)
    exact mem_insert.mpr (.inr (r.resolve_right dh))
  have := (card_le_card sub).trans (card_insert_le _ _)
  omega

end
end V6.Joint
