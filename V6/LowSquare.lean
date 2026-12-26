import V6.LowSquarePair

/-! The two initial reductions of Lemma 3.5. First split by the root.
Then bound the diagonal by the exact number of marks. The remaining term
is a weighted count of triples with terminal different from the root. -/
namespace V6.LowSquare
open Color Graph Graph.Chain Loss Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D}
  {x y z t : V} {T : Finset V} {π : V → V → Color V D} {Ω : V → ℝ}

theorem square [DecidableEq V] (h : G.Critical D) (p : Realizes G T π)
    (low : ∀ x ∈ T, 3 * G.deg x < D) (hp : ∀ x ∈ T, 0 < Ω x) (c : ℝ) :
    ∑ z, (K₀ G T π c z)^2 ≤
    c^2 * ∑ x ∈ T, g G D x / G.deg x * ∑ y ∈ G.N x,
      (f G D x * g G D x +
        (∑ t ∈ T.erase x, 2 * F G D Ω x t * count G (π x y) x y t) / G.deg x) := by
  refine (square_all h p low hp c).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (g_nonneg h (low x hx)) (Nat.cast_nonneg _))
  apply sum_le_sum
  intro y hy
  rw [← add_sum_erase T _ hx,sum_div]
  exact add_le_add (diagonal_count h (hp x hx) (low x hx) (p x hx y hy)) le_rfl

theorem K₀_mass (h : G.Critical D) (p : Realizes G T π) (c : ℝ) :
    ∑ z, K₀ G T π c z = c * ∑ x ∈ T, f G D x * g G D x := by
  unfold K₀
  rw [← mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [← mul_sum,column_mass h p hx]
  field_simp [(degpos h x).ne']
  ring

theorem K₀_support {U : Finset V} (p : Realizes G T π) (tu : T ⊆ U)
    (hz : z ∉ G.ball2 U) (c : ℝ) : K₀ G T π c z = 0 := by
  suffices (∑ x ∈ T, g G D x / G.deg x * column G π x z) = 0 by
    rw [K₀,this,mul_zero]
  apply sum_eq_zero
  intro x hx
  suffices column G π x z = 0 by rw [this,mul_zero]
  apply sum_eq_zero
  intro y hy
  have n : y ∉ G.N z := by
    intro e
    have yu : y ∈ G.ball1 U :=
      mem_union_right _ (mem_biUnion.mpr ⟨x,tu hx,hy⟩)
    exact hz (mem_union_right _ (mem_biUnion.mpr
      ⟨y,yu,mem_N.mpr (G.symm (mem_N.mp e))⟩))
  have a := prob_le (p x hx y hy) z
  rw [if_neg n] at a
  exact le_antisymm a (prob_nonneg _ _ _ _)

/-- The quantity assigned to the marked part of a vertex's deficiency. -/
theorem mark_weight (h : G.Critical D) (low : 3 * G.deg x < D) :
    f G D x * g G D x = (D : ℝ) - 3 * G.deg x + g G D x := by
  have hd : (0:ℝ) < D := by exact_mod_cast lt_of_lt_of_le (h.deg_pos x) (h.cap x)
  have le : 3 * (G.deg x : ℝ) < D := by exact_mod_cast low
  have nz : 0 < 1 - (G.deg x : ℝ) / D := by
    rw [sub_pos,div_lt_iff₀ hd,one_mul]
    linarith [degpos h x]
  rw [f,Nat.cast_add,Nat.cast_one,Nat.cast_sub (h.cap x),g]
  have sub : 0 < (D : ℝ) - G.deg x := by linarith [degpos h x]
  field_simp [hd.ne',nz.ne',sub.ne']
  ring

end
end V6.LowSquare
