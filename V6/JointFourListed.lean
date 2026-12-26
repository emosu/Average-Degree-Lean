import V6.JointFourCover
import V6.JointSupply

/-! Apply the two palette regimes of Section 7 to the two-move argument. -/
namespace V6.Joint
open Color Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {D : ℕ} {P : Color V D} {x y t u : V}
    {c δ ε : Fin D} {I R : Finset (Fin D)} {E : Finset (V × V)}
    {K L : V × V → Finset (Fin D)} {p q : V × V} {fixed : Bool} {j n b r l : ℕ}

structure Listed (P : Color V D) (x y : V) (c : Fin D) (I R : Finset (Fin D))
    (fixed : Bool) (l j n r : ℕ) (p : V × V) (K L : Finset (Fin D)) : Prop where
  edge : P.edge p.1 p.2 c
  tx : p.2 ≠ x
  move : Allowed P x y p.1 fixed I l K
  avoid : c ∉ K
  labels : L.Nonempty
  missing : ∀ δ ∈ L, P.miss p.2 δ
  fresh : ∀ δ ∈ L, δ ∉ K
  outside : fixed = true → ∀ δ ∈ L, δ ∉ P.missing x
  count : ∀ δ ∈ L, Many R (targets P x p.2 δ R fixed j n) fixed r

theorem Listed.opposite (h : P.Blank x y) (hd : ∀ z, P.deg x y z ≤ D)
    (cc : ¬ P.miss x c) (a : Room P x I R fixed l b r n)
    (budget : 2*b+j+10 ≤ n)
    (first : Listed P x y c I R fixed l j n r p (K p) (L p))
    (second : Listed P x y c I R fixed l j n r q (K q) (L q))
    (ne : p ≠ q) (nr : (p.2,p.1) ≠ q)
    (d : δ ∈ L p) (e : ε ∈ L q) (diff : δ ≠ ε) :
    ε ∈ K p ∨ δ ∈ K q := by
  have dist : ¬ (p.1 = q.1 ∧ p.2 = q.2 ∨ p.1 = q.2 ∧ p.2 = q.1) := by
    rintro (⟨m,n⟩|⟨m,n⟩)
    · exact ne (Prod.ext m n)
    exact nr (Prod.ext n m)
  refine cover (fixed:=fixed) h hd cc first.edge second.edge dist first.tx second.tx
    (first.missing δ d) (second.missing ε e) first.move.move second.move.move
    first.avoid second.avoid (first.fresh δ d) (second.fresh ε e)
    a.sub (a.cap first.move) (a.cap second.move) ?_ budget diff
  have f := first.count δ d
  have s := second.count ε e
  by_cases hf : fixed = true
  · obtain ⟨r₀,rs⟩ := a.fixed_size hf
    simp only [Many,if_pos hf] at f s
    simp only [Plenty,if_pos hf]
    exact ⟨first.outside hf δ d,second.outside hf ε e,r₀.symm ▸ first.move.reserve.symm,
      r₀.symm ▸ second.move.reserve.symm,rs.ge,f,s⟩
  have h₀ : fixed = false := Bool.eq_false_iff.mpr hf
  simp only [Plenty,if_neg hf]
  exact ⟨a.plenty f h₀,a.plenty s h₀⟩

omit [Fintype V] in
theorem Room.four_slots (a : Room P x I R fixed l b r n) :
    4*(if fixed then 0 else b)+3 ≤ R.card := by
  by_cases hf : fixed = true
  · simp [hf,(a.fixed_size hf).2]
  have h₀ : fixed = false := Bool.eq_false_iff.mpr hf
  have m := (Nat.mul_le_mul_right (2*b+5) a.pos).trans (a.large h₀).2
  rw [if_neg hf]
  omega

omit [Fintype V] in
theorem Room.four_used (a : Room P x I R fixed l b r n)
    (m : Allowed P x y t fixed I l (K p)) :
    (R ∩ K p).card ≤ if fixed then 0 else b := by
  by_cases hf : fixed = true
  · rw [if_pos hf,(a.fixed_size hf).1,disjoint_iff_inter_eq_empty.mp m.reserve.symm]
    simp
  rw [if_neg hf]
  exact (card_le_card inter_subset_right).trans (a.cap m)

end
end V6.Joint
