import V6.LowSquareBase

/-! Split the complete square between the two roots, then use the
incidence bound on the opposite column only. No independence is assumed
between choices of missing sets at different blanks. -/
namespace V6.LowSquare
open Color Graph Graph.Chain Loss Finset
open scoped Classical
noncomputable section
variable {V : Type} {x y z t : V} {T : Finset V} {Ω : V → ℝ}

theorem share_add (hx : 0 < Ω x) (ht : 0 < Ω t) :
    share Ω x t + share Ω t x = 1 := by
  have pos : 0 < Ω x ^ 2 + Ω t ^ 2 := by positivity
  unfold share
  rw [add_comm (Ω t ^ 2) (Ω x ^ 2),← add_div,add_comm (Ω t ^ 2) (Ω x ^ 2),div_self pos.ne']

theorem split_square (hp : ∀ x ∈ T, 0 < Ω x) (a : V → ℝ) :
    (∑ x ∈ T, a x)^2 = ∑ x ∈ T, ∑ t ∈ T, 2 * share Ω x t * a x * a t := by
  have one (x) (hx : x ∈ T) (t) (ht : t ∈ T) :
      a x * a t = share Ω x t * a x * a t + share Ω t x * a t * a x := by
    calc
      _ = (share Ω x t + share Ω t x) * a x * a t := by rw [share_add (hp x hx) (hp t ht),one_mul]
      _ = _ := by ring
  rw [pow_two,sum_mul]
  simp_rw [mul_sum]
  calc
    _ = ∑ x ∈ T, ∑ t ∈ T, (share Ω x t * a x * a t + share Ω t x * a t * a x) :=
      sum_congr rfl fun x hx => sum_congr rfl fun t ht => one x hx t ht
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun x t => share Ω t x * a t * a x), ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [← sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring

variable [Fintype V] {D : ℕ} {G : Graph V} {P : Color V D} {π : V → V → Color V D}

theorem degpos (h : G.Critical D) (x : V) : (0:ℝ) < G.deg x := by
  exact_mod_cast h.deg_pos x

theorem g_nonneg (h : G.Critical D) (hx : 3 * G.deg x < D) : 0 ≤ g G D x := by
  have hd : (0:ℝ) < D := by exact_mod_cast lt_of_lt_of_le (h.deg_pos x) (h.cap x)
  have h' : 3 * (G.deg x : ℝ) < D := by exact_mod_cast hx
  unfold g
  apply div_nonneg
  · rw [sub_nonneg,← mul_div_assoc,div_le_iff₀ hd,one_mul]
    exact h'.le
  · rw [sub_nonneg,div_le_iff₀ hd,one_mul]
    exact_mod_cast h.cap x

theorem F_nonneg (h : G.Critical D) (ht : 3 * G.deg t < D) (Ω : V → ℝ) (x : V) :
    0 ≤ F G D Ω x t := by
  have hg := g_nonneg h ht
  unfold F share
  positivity

theorem diagonal (h : G.Critical D) (hx : 0 < Ω x) :
    2 * F G D Ω x x = g G D x := by
  have a := share_add hx hx
  unfold F
  rw [div_self (degpos h x).ne',one_mul]
  calc
    _ = g G D x * (share Ω x x + share Ω x x) := by ring
    _ = _ := by rw [a,mul_one]

theorem diagonal_count (h : G.Critical D) (hx : 0 < Ω x) (hl : 3 * G.deg x < D)
    (b : Frame G P x y) :
    2 * F G D Ω x x * count G P x y x / G.deg x ≤ f G D x * g G D x := by
  rw [diagonal h hx,div_le_iff₀ (degpos h x)]
  exact (mul_le_mul_of_nonneg_left (count_le h b x) (g_nonneg h hl)).trans_eq (by ring)

/-- One ordered pair in the expansion. -/
private theorem pair_bound (h : G.Critical D) (p : Realizes G T π)
    (low : ∀ x ∈ T, 3 * G.deg x < D) (hx : x ∈ T) (ht : t ∈ T) :
    ∑ z, 2 * share Ω x t * (g G D x / G.deg x * column G π x z) *
      (g G D t / G.deg t * column G π t z) ≤
    (g G D x / G.deg x) * ∑ y ∈ G.N x,
      2 * F G D Ω x t * count G (π x y) x y t / G.deg x := by
  let w := g G D x / G.deg x * (2 * F G D Ω x t / G.deg x)
  have dx := degpos h x
  have hw : 0 ≤ w := by
    have hg := g_nonneg h (low x hx)
    have hf := F_nonneg h (low t ht) Ω x
    unfold w
    positivity
  calc
    _ = w * ∑ z, column G π x z * column G π t z := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      unfold w F
      field_simp [dx.ne',(degpos h t).ne']
      ring
    _ ≤ w * ∑ y ∈ G.N x, count G (π x y) x y t :=
      mul_le_mul_of_nonneg_left (overlap p ht x) hw
    _ = _ := by
      unfold w
      rw [mul_assoc,mul_sum]
      congr 1
      exact sum_congr rfl fun y _ => by ring

theorem square_all (h : G.Critical D) (p : Realizes G T π)
    (low : ∀ x ∈ T, 3 * G.deg x < D) (hp : ∀ x ∈ T, 0 < Ω x) (c : ℝ) :
    ∑ z, (K₀ G T π c z)^2 ≤
    c^2 * ∑ x ∈ T, g G D x / G.deg x * ∑ y ∈ G.N x,
      ∑ t ∈ T, 2 * F G D Ω x t * count G (π x y) x y t / G.deg x := by
  simp only [K₀,mul_pow,split_square hp]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  rw [sum_comm,sum_comm (s := G.N x),mul_sum]
  exact sum_le_sum fun t ht => pair_bound h p low hx ht

end
end V6.LowSquare
